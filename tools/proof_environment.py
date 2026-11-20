#!/usr/bin/env python3
"""Inventory, export and restore a local offline proof environment.

This is an administrative integrity tool. The expected manifest digest must come
from a trusted external release record; neither a hash nor a successful import
establishes publisher authenticity or correspondence of binaries to sources.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import stat
import subprocess
import tempfile

# This administrative source tool uses the same validator as the installed API.
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from geolean.core.proof_environment import (FORMAT, canonical, digest, file_hash,
    safe_path, inventory, verify_tree, load_manifest)


def export_environment(compiler, project, destination):
    destination = destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError('Export destination already exists')
    compiler = compiler.resolve()
    toolchain = compiler.parent.parent
    project = project.resolve()
    if any(destination.resolve().is_relative_to(source) for source in (project, toolchain)):
        raise ValueError('Export destination must be outside the project and toolchain')
    if not (project / '.lake/packages').is_dir() or not (toolchain / 'lib/lean').is_dir():
        raise ValueError('Missing toolchain or dependency project')
    # Capture version before copying; the complete copied tree is measured below.
    version = subprocess.check_output([str(compiler), '--version'], text=True).strip()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.geolean-export-', dir=destination.parent) as temporary:
        staging = Path(temporary) / 'bundle'
        data = staging / 'data'
        data.mkdir(parents=True)
        shutil.copytree(toolchain, data / 'toolchain', symlinks=True)
        shutil.copytree(project, data / 'project', symlinks=True)
        manifest = {
            'format': FORMAT, 'platform': {'system': platform.system(), 'machine': platform.machine()},
            'compiler': {'version': version, 'relative_path': 'toolchain/bin/lean'},
            'trust': {'mode': 'measured-binary-TCB', 'source_rebuild_established': False,
                      'publisher_authentication_established': False,
                      'limits': ['Imported compiled artifacts and runtime libraries remain TCB.',
                                 'This inventory measures selected Lean files, including sources and toolchain resources.',
                                 'Python runtime/dependencies, host OS, loader and system libraries remain outside this snapshot.',
                                 'Trusted local administrator and no concurrent hostile filesystem mutation are required.']},
            'inventory': inventory(data),
        }
        (staging / 'manifest.json').write_bytes(canonical(manifest))
        verify_tree(data, manifest)
        if destination.exists() or destination.is_symlink():
            raise ValueError('Export destination appeared concurrently')
        staging.rename(destination)
    return {'passed': True, 'manifest_sha256': digest(canonical(manifest)),
            'entries': len(manifest['inventory']), 'destination': str(destination)}


def restore_environment(bundle, destination, expected):
    manifest = load_manifest(bundle / 'manifest.json', expected)
    verify_tree(bundle / 'data', manifest)
    destination = destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError('Restore destination already exists')
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.geolean-restore-', dir=destination.parent) as temporary:
        staging = Path(temporary) / 'environment'
        shutil.copytree(bundle / 'data', staging, symlinks=True)
        result = verify_tree(staging, manifest)
        if destination.exists() or destination.is_symlink():
            raise ValueError('Restore destination appeared concurrently')
        staging.rename(destination)
    return dict(result, destination=str(destination), network_used=False,
                replay_established=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    export = commands.add_parser('export')
    export.add_argument('--lean', required=True, type=Path)
    export.add_argument('--project', required=True, type=Path)
    export.add_argument('--destination', required=True, type=Path)
    for name in ['verify', 'restore']:
        child = commands.add_parser(name)
        child.add_argument('--bundle', required=True, type=Path)
        child.add_argument('--expected', required=True, help='Externally trusted SHA256 of manifest.json')
        if name == 'restore':
            child.add_argument('--destination', required=True, type=Path)
    args = parser.parse_args()
    if args.command == 'export':
        result = export_environment(args.lean, args.project, args.destination)
    elif args.command == 'restore':
        result = restore_environment(args.bundle, args.destination, args.expected)
    else:
        manifest = load_manifest(args.bundle / 'manifest.json', args.expected)
        result = verify_tree(args.bundle / 'data', manifest)
    print(json.dumps(result))


if __name__ == '__main__':
    main()
