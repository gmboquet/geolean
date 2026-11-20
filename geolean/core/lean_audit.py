"""Shared named-declaration axiom policy for owned kernel replay drivers."""
import re

ALLOWED = frozenset({'propext', 'Classical.choice', 'Quot.sound'})


def audit_declaration(diagnostic, *names):
    """Read every compiler observation of a declaration, including its aliases."""
    alternatives = '|'.join(map(re.escape, names))
    pattern = (
        r"^(?:[^\r\n]+:\d+:\d+:[ \t]*(?:info:[ \t]*)?)?[ \t]*"
        rf"'(?:{alternatives})' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        r"[ \t]*\r?$"
    )
    reports = {
        frozenset(item.strip() for item in match.group(1).split(',') if item.strip())
        if match.group(1) is not None else frozenset()
        for match in re.finditer(pattern, diagnostic, re.MULTILINE)
    }
    axioms = frozenset().union(*reports)
    return {'printed': bool(reports), 'axioms': sorted(axioms),
            'passed': len(reports) == 1 and axioms <= ALLOWED}


def audit(diagnostic, names):
    return {name: audit_declaration(diagnostic, name) for name in names}
