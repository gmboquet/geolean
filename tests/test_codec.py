from hashlib import sha256

import pytest

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, digest, ingress, read_limited
from geolean.core.errors import VerificationError


GOLDENS = (
    (
        b" { \t } \n",
        b"{}",
        "23044583de1f60a5e4609d533176b3fe4082a4d40a967761c9717ca9e3333621",
    ),
    (
        br'{"z":"\u0041","A":[true,false,null,9223372036854775807,-9223372036854775808]}',
        b'{"A":[true,false,null,9223372036854775807,-9223372036854775808],"z":"A"}',
        "f92374480bd4a8eb9ad585d616a8e0444a335d770dd2c2484658c58c3395058f",
    ),
    (
        br'{"slash":"\u005c","q":"\u0022","r":"3/2"}',
        br'{"q":"\"","r":"3/2","slash":"\\"}',
        "8b48ebcebc796f89dccbd7ac968852e7dd7c7ad27d75b51a0dd9cd6b4191f1d1",
    ),
)

WIRE_CONTROLS = (
    (b'{"x":1,"x":2}', "DUPLICATE_KEY"),
    (b"-0", "NONCANONICAL_INTEGER"),
    (b"\xff", "UTF8_ERROR"),
    (b"\xef\xbb\xbf{}", "BOM_FORBIDDEN"),
    (br'"\ud800"', "NONASCII_SEMANTIC_STRING"),
    (b"[" * 129 + b"0" + b"]" * 129, "DEPTH_LIMIT"),
)

SHARED_CONTROLS = (
    (b"1.0", 1.0, "FLOAT_TOKEN"),
    (b"9223372036854775808", 9223372036854775808, "INTEGER_LIMIT"),
    (br'"\u03b8"', "θ", "NONASCII_SEMANTIC_STRING"),
)


@pytest.mark.parametrize("raw, expected, pinned_legacy_digest", GOLDENS)
def test_retained_canonical_bytes_and_digests(raw, expected, pinned_legacy_digest, tmp_path):
    packet = tmp_path / "packet.json"
    packet.write_bytes(raw)
    with packet.open("rb") as source:
        value = read_limited(source)
    assert ingress(raw) == ingress(value) == value
    assert canonical(value) == expected
    assert sha256(b"scicert-core/0.2\0" + canonical(value)).hexdigest() == pinned_legacy_digest
    assert digest(value) == "sha256:" + sha256(b"geolean-core/0.2\0" + expected).hexdigest()


@pytest.mark.parametrize("raw, code", WIRE_CONTROLS + tuple((raw, code) for raw, _, code in SHARED_CONTROLS))
def test_retained_byte_controls(raw, code, tmp_path):
    packet = tmp_path / "packet.json"
    packet.write_bytes(raw)
    with packet.open("rb") as source, pytest.raises(VerificationError) as rejected:
        read_limited(source)
    assert rejected.value.code == code
    with pytest.raises(VerificationError) as rejected:
        ingress(raw)
    assert rejected.value.code == code


@pytest.mark.parametrize("raw, value, code", SHARED_CONTROLS)
def test_retained_value_controls(raw, value, code):
    with pytest.raises(VerificationError) as wire:
        decode(raw)
    with pytest.raises(VerificationError) as memory:
        ingress(value)
    assert wire.value.code == memory.value.code == code


@pytest.mark.parametrize("raw, value", [(b"[[]]", [[]]), (b'{"x":{}}', {"x": {}})])
def test_canonical_rejects_an_empty_container_beyond_the_depth_limit(raw, value):
    limits = Limits(depth=1)
    for encode, argument in [(decode, raw), (canonical, value), (ingress, value)]:
        with pytest.raises(VerificationError) as rejected:
            encode(argument, limits)
        assert rejected.value.code == "DEPTH_LIMIT"
    boundary = Limits(depth=2)
    assert canonical(value, boundary) == raw
    assert decode(raw, boundary) == value
