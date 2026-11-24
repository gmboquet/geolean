#!/usr/bin/env python3
"""Restore a selected Linux aarch64 proof environment and replay original fixtures."""

import argparse
import json
from pathlib import Path
import platform
import tempfile

from proof_environment import restore_environment
from replay_bounded_iteration import replay

from geolean.core.identity import build_identity
from geolean.core.proof_environment import digest, file_hash, load_manifest


LINUX_AARCH64 = {'system': 'Linux', 'machine': 'aarch64'}
LEAN = 'toolchain/bin/lean'


def restore_and_replay(bundle, manifest_pin, compiler_pin, checker_pin, lock_project,
                       destination, seconds):
    """Gate replay on exact native platform, compiler, source, and lock selection."""
    if {'system': platform.system(), 'machine': platform.machine()} != LINUX_AARCH64:
        raise ValueError('Linux proof replay requires a Linux aarch64 host')

    manifest_path = bundle / 'manifest.json'
    manifest = load_manifest(manifest_path, manifest_pin)
    if manifest['platform'] != LINUX_AARCH64:
        raise ValueError('Selected proof environment is not Linux aarch64')
    if manifest['compiler']['relative_path'] != LEAN:
        raise ValueError('Selected proof environment uses a different compiler path')
    compiler = manifest['inventory'].get(LEAN, {})
    if compiler.get('type') != 'file' or compiler.get('sha256') != compiler_pin:
        raise ValueError('Selected Linux compiler digest mismatch')
    if build_identity() != checker_pin:
        raise ValueError('Selected GeoLean checker digest mismatch')

    original_manifest = manifest_path.read_bytes()
    if digest(original_manifest) != manifest_pin:
        raise ValueError('Selected proof environment manifest changed')
    destination = destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError('Replay destination already exists')
    destination.parent.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix='.geolean-linux-', dir=destination.parent) as work:
        stage = Path(work) / 'result'
        restored = stage / 'bundle'
        restore = restore_environment(bundle, restored / 'data', manifest_pin,
                                      lock_project=lock_project)
        (restored / 'manifest.json').write_bytes(original_manifest)
        if file_hash(restored / 'data' / LEAN) != compiler_pin:
            raise ValueError('Restored Linux compiler digest mismatch')

        observed = replay(restored, manifest_pin, stage / 'replay', seconds)
        if observed['checker_build'] != checker_pin or build_identity() != checker_pin:
            raise ValueError('Selected GeoLean checker changed during Linux replay')
        receipt = {
            'format': 'geolean-linux-environment-replay/1',
            'platform': LINUX_AARCH64,
            'compiler_sha256': compiler_pin,
            'checker_build': checker_pin,
            'manifest_sha256': manifest_pin,
            'project_configuration': restore['project_configuration'],
            'restored': {'path': 'bundle/data', 'inventory_entries': restore['entries'],
                         'file_bytes': restore['file_bytes']},
            'replay': {'path': 'replay/report.json',
                       'sha256': file_hash(stage / 'replay' / 'report.json'),
                       'accepted_cases': sorted(observed['cases']),
                       'rejected_controls': sorted(observed['controls'])},
        }
        (stage / 'receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
        if destination.exists() or destination.is_symlink():
            raise ValueError('Replay destination appeared concurrently')
        stage.rename(destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', type=Path, required=True)
    parser.add_argument('--expected', required=True, help='Independently selected manifest SHA-256')
    parser.add_argument('--compiler-sha256', required=True)
    parser.add_argument('--checker-build', required=True)
    parser.add_argument('--lock-project', type=Path, required=True)
    parser.add_argument('--destination', type=Path, required=True)
    parser.add_argument('--seconds', type=int, default=240, help='Wall budget per proof replay')
    args = parser.parse_args()
    print(json.dumps(restore_and_replay(args.bundle, args.expected, args.compiler_sha256,
                                        args.checker_build, args.lock_project, args.destination,
                                        args.seconds), sort_keys=True))


if __name__ == '__main__':
    main()
