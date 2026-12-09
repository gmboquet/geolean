#!/usr/bin/env python3
"""Check that the local Mathlib forwarders preserve their old source API."""

import hashlib
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MIRRORS = ROOT / 'lean/GeoLean/Foundation/Mathlib'
UPSTREAM = ROOT / '.lake/packages/mathlib/Mathlib'
PRE_REWRITE_COMMIT = '2e75f5bd791b0e8d3a7cfe32cb4c6fbc0c72879d'
PINNED_MATHLIB_COMMIT = 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
EXPECTED_FORWARDERS = 74


def git(*args, cwd=ROOT):
    return subprocess.run(['git', *args], cwd=cwd, check=True,
                          capture_output=True).stdout


def main():
    mathlib_head = git('rev-parse', 'HEAD', cwd=UPSTREAM.parent).decode().strip()
    if mathlib_head != PINNED_MATHLIB_COMMIT:
        raise ValueError('Mathlib checkout differs from the pinned source')
    paths = sorted(MIRRORS.rglob('*.lean'))
    if len(paths) != EXPECTED_FORWARDERS:
        raise ValueError('Mathlib forwarder inventory drift')
    old_bytes = 0
    for path in paths:
        relative = path.relative_to(MIRRORS)
        module = '.'.join(relative.with_suffix('').parts)
        expected = (f'/- Forwarder to the pinned Mathlib source; '
                    f'see lakefile.toml. -/\nimport Mathlib.{module}\n').encode()
        if path.read_bytes() != expected:
            raise ValueError(f'{relative}: forwarder source drift')
        upstream = UPSTREAM / relative
        if not upstream.is_file():
            raise ValueError(f'{relative}: pinned Mathlib source absent')
        original = git('show', f'{PRE_REWRITE_COMMIT}:' +
                       str(path.relative_to(ROOT)))
        normalized = original.replace(b'GeoLean.Foundation.Mathlib.',
                                      b'Mathlib.')
        if hashlib.sha256(normalized).digest() != hashlib.sha256(
                upstream.read_bytes()).digest():
            raise ValueError(f'{relative}: original differs from pinned Mathlib')
        old_bytes += len(original)
    print({'forwarders_checked': len(paths),
           'original_source_bytes_equivalent_to_pinned_mathlib': old_bytes,
           'pinned_mathlib_commit': mathlib_head})


if __name__ == '__main__':
    main()
