import pytest

from geolean.core.codec import decode, raw_digest
from tools.replay_e2e_joint_confirmation import (
    LIMITS, ROWS, ROW_BYTES, check_campaign_digests, check_capture, check_design, originals,
)


def test_retained_rows_check_inactive_bytes_as_well_as_history_counts():
    inputs = originals()
    registration, attempt, capture, report = (
        decode(inputs[name + ".json"], LIMITS) for name in ("registration", "attempt", "collection", "report")
    )
    tape = check_capture(registration, attempt, capture)
    check_design(registration["design"])
    assert check_campaign_digests(registration, tape, report)[0] == 199

    # The first parameter word has no effect on the frozen output branches.
    changed = bytes([tape[0] ^ 1]) + tape[1:]
    report["all_campaigns"]["campaign-01"]["tape_sha256"] = raw_digest(changed[:ROWS * ROW_BYTES])
    with pytest.raises(ValueError, match="Wrong retained row-output digest for campaign-01"):
        check_campaign_digests(registration, changed, report)
