from contextlib import closing
import sqlite3

import pytest

from geolean.core.codec import canonical, decode
from tools.replay_fixed_campaign import originals, projection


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
