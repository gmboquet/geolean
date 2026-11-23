from contextlib import closing
import sqlite3

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from tools.replay_fixed_campaign import ArchivedTrust, originals, projection


def test_retained_fixed_count_checks_the_audit_payloads(tmp_path):
    inputs = originals()
    ledger = tmp_path / "ledger.sqlite"
    ledger.write_bytes(inputs["sample_and_exposure_ledger.sqlite"])
    report = decode(inputs["sample_and_exposure_ledger.json"])
    packet, stats = projection(ledger, report)
    assert len(packet[2]) == stats["sample_size"] == 768
    assert stats["partition_exposures"] == {"fit": 256, "calibration": 256, "confirmation": 256}

    with closing(sqlite3.connect(ledger)) as database:
        sequence, raw = database.execute("SELECT seq, payload FROM audit ORDER BY seq DESC LIMIT 1").fetchone()
        event = decode(raw)
        event["sample_size"] += 1
        database.execute("UPDATE audit SET payload = ? WHERE seq = ?", (canonical(event), sequence))
        database.commit()
    with pytest.raises(ValueError, match=f"Audit chain payload at {sequence}"):
        projection(ledger, report)


def test_retained_signatures_bind_each_feedback_even_with_matching_attachment_digests(tmp_path):
    pytest.importorskip("cryptography")
    inputs = originals()
    ledger = tmp_path / "ledger.sqlite"
    ledger.write_bytes(inputs["sample_and_exposure_ledger.sqlite"])
    report = decode(inputs["sample_and_exposure_ledger.json"])
    trust = ArchivedTrust(report)
    packet, stats = projection(ledger, report, trust=trust)
    assert stats["outcomes"] == {"COMPLETED": 768}
    assert len(packet[2]) == 768

    with closing(sqlite3.connect(ledger)) as database:
        originals_by_event = database.execute(
            "SELECT feedback, attestation, review_signature FROM lineage_feedback ORDER BY event_id LIMIT 2"
        ).fetchall()
        (subject, raw, signature), (_, _, other_signature) = originals_by_event
        for substitute in (bytes([signature[0] ^ 1]) + signature[1:], other_signature):
            attestation = decode(raw)
            attestation["signature"]["sha256"] = raw_digest(substitute)
            database.execute("UPDATE lineage_feedback SET attestation = ?, review_signature = ? WHERE feedback = ?",
                             (canonical(attestation), substitute, subject))
            database.commit()
            assert projection(ledger, report)[1] == stats
            with pytest.raises(ValueError, match=f"Invalid archived signature for {subject}"):
                projection(ledger, report, trust=trust)
