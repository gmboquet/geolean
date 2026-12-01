import os
from pathlib import Path
import subprocess

import pytest

from geolean.core.errors import VerificationError
from geolean.core.json_admission_native import MODULES, render_admission
from geolean.core.lean_audit import audit


RAW = b'{ "k" : [ "\\u0061", 42 ] }\n'


def render(raw=RAW, **options):
    return render_admission("candidate", raw, original_bytes="Selected.originalBytes", lean_limits="selectedLimits",
                            **options)


def test_renders_parser_admission_from_exact_bytes_and_limits():
    source = render()
    assert "parseBytes Selected.originalBytes selectedLimits = .ok candidateValue" in source
    assert "Selected.originalBytes = candidateBytes" in source
    assert "checkDocumentLimits selectedLimits candidateBytes candidateValue = true" in source
    assert "decoder_complete _ _ _ candidateValid (checkDocumentLimits_sound candidateOriginalLimits)" in source


def test_rejects_bad_bindings_and_excess_generated_source():
    with pytest.raises(VerificationError, match="WIRE_GRAMMAR_BINDING"):
        render_admission("candidate", RAW, original_bytes="original (other)", lean_limits="limits")
    with pytest.raises(VerificationError, match="KERNEL_SOURCE_BYTE_LIMIT"):
        render(source_limit=len(render()) - 1)


def test_rejects_duplicate_original_keys():
    with pytest.raises(VerificationError, match="DUPLICATE_KEY"):
        render(b'{"k":1,"\\u006b":2}')


@pytest.mark.parametrize(("changed", "string_chars", "failure"), (
    (False, 8192, None),
    (True, 8192, "Selected.originalBytes = candidateBytes"),
    (False, 0, "checkDocumentLimits selectedLimits candidateBytes candidateValue = true"),
))
def test_kernel_checks_spelling_and_limits(tmp_path, changed, string_chars, failure):
    compiler = os.environ.get("GEOLEAN_TEST_ADMISSION_LEAN")
    import_path = os.environ.get("GEOLEAN_TEST_ADMISSION_IMPORT_PATH")
    if compiler is None or import_path is None:
        pytest.skip("Select the Lean compiler and import paths for the scoped wire kernel checks")
    imports = "".join(f"import {module}\n" for module in MODULES)
    original = RAW.replace(b"\\u0061", b"a") if changed else RAW
    bytes_literal = ", ".join(str(byte) for byte in original)
    source = imports + f"""
def Selected.originalBytes : List UInt8 := [{bytes_literal}]
def selectedLimits : GeoLean.Wire.Limits := {{stringChars := {string_chars}}}
""" + render()
    entry = tmp_path / "Admission.lean"
    entry.write_text(source, encoding="ascii")
    actual = subprocess.run(
        [str(Path(compiler)), "-j", "1", "--tstack=65536", str(entry)], cwd=tmp_path,
        env={**os.environ, "LEAN_PATH": import_path}, text=True, capture_output=True, check=False, timeout=30,
    )
    log = actual.stdout + actual.stderr
    if failure is not None:
        assert actual.returncode != 0 and failure in log, log
    else:
        assert actual.returncode == 0, log
        rows = audit(log, ("candidateOriginalBytes", "candidateOriginalLimits", "candidateParse"))
        assert all(row["passed"] and row["printed"] for row in rows.values()), log
