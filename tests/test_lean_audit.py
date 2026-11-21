import pytest

from geolean.core.lean_audit import audit_declaration


NAME = "GeoLeanReplay.certified"
PLAIN = f"'{NAME}' does not depend on any axioms\n"
STANDARD = f"Replay.lean:4:0: info: '{NAME}' depends on axioms: [propext,\n  Quot.sound]\n"
FORBIDDEN = f"'{NAME}' depends on axioms: [sorryAx]\n"
ALIAS = "'certified' depends on axioms: [sorryAx]\n"


@pytest.mark.parametrize(
    ("diagnostic", "printed", "passed", "axioms"),
    [
        (PLAIN, True, True, []),
        (STANDARD, True, True, ["Quot.sound", "propext"]),
        (PLAIN + PLAIN, True, True, []),
        (FORBIDDEN, True, False, ["sorryAx"]),
        (PLAIN + STANDARD, True, False, ["Quot.sound", "propext"]),
        (PLAIN + ALIAS, True, False, ["sorryAx"]),
        ("'Different.certified' does not depend on any axioms\n", False, False, []),
    ],
    ids=["closed", "multiline", "repeated", "forbidden", "conflict", "forbidden-alias", "missing"],
)
def test_named_axiom_audit_checks_every_report(diagnostic, printed, passed, axioms):
    assert audit_declaration(diagnostic, NAME, "certified") == {
        "printed": printed,
        "passed": passed,
        "axioms": axioms,
    }
