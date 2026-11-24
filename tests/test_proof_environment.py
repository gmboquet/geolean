"""Adversarial integrity cases for administrative dependency transport.

No toy inventory is evidence of an actual Lean bootstrap; release evidence is
produced separately using the real compiler, source archives and replay backend.
"""
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import platform
import tarfile
import pytest

TOOLS = Path(__file__).resolve().parents[1] / 'tools'


def load(name):
    spec = importlib.util.spec_from_file_location(name, TOOLS / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


env = load('proof_environment')
bootstrap = load('bootstrap_dependencies')


@pytest.fixture
def bundle(tmp_path):
    root = tmp_path / 'bundle'
    data = root / 'data'
    (data / 'toolchain/bin').mkdir(parents=True)
    (data / 'project/.lake/packages/mathlib').mkdir(parents=True)
    compiler = data / 'toolchain/bin/lean'
    compiler.write_bytes(b'fixture compiler')
    compiler.chmod(0o755)
    (data / 'toolchain/bin/lean-link').symlink_to('lean')
    (data / 'project/.lake/packages/mathlib/A.olean').write_bytes(b'compiled fixture')
    manifest = {'format': env.FORMAT,
                'platform': {'system': platform.system(), 'machine': platform.machine()},
                'compiler': {'version':'fixture compiler','relative_path':'toolchain/bin/lean'}, 'trust': {'mode':'measured-binary-TCB','source_rebuild_established':False,'publisher_authentication_established':False,'limits':[]}, 'inventory': env.inventory(data)}
    encoded = env.canonical(manifest)
    (root / 'manifest.json').write_bytes(encoded)
    return root, manifest, env.digest(encoded)


def test_restore_checks_pinned_manifest_and_exact_bytes(bundle, tmp_path):
    root, manifest, expected = bundle
    destination = tmp_path / 'restored'
    report = env.restore_environment(root, destination, expected)
    assert report['passed'] and report['network_used'] is False
    assert report['replay_established'] is False
    assert env.inventory(destination) == manifest['inventory']
    assert (destination / 'toolchain/bin/lean-link').is_symlink()
    with pytest.raises(ValueError, match='already exists'):
        env.restore_environment(root, destination, expected)


def write_project_configuration(project):
    project.mkdir(parents=True, exist_ok=True)
    for name in env.PROJECT_CONFIGURATION:
        (project / name).write_bytes(name.encode('ascii') + b'\n')


def test_selected_project_configuration_checks_exact_bundle_lock_on_restore(bundle, tmp_path):
    root, manifest, _ = bundle
    write_project_configuration(root / 'data/project')
    manifest['inventory'] = env.inventory(root / 'data')
    encoded = env.canonical(manifest)
    (root / 'manifest.json').write_bytes(encoded)
    expected = env.digest(encoded)

    selected = tmp_path / 'selected'
    write_project_configuration(selected)
    verified = env.verify_environment(root, expected, lock_project=selected)
    assert set(verified['project_configuration']) == set(env.PROJECT_CONFIGURATION)
    restored = env.restore_environment(root, tmp_path / 'bound', expected, lock_project=selected)
    assert restored['project_configuration'] == verified['project_configuration']

    lock = selected / 'lake-manifest.json'
    lock.write_bytes(lock.read_bytes().replace(b'lake', b'fake', 1))
    destination = tmp_path / 'refused'
    with pytest.raises(ValueError, match='selected project configuration: lake-manifest.json'):
        env.restore_environment(root, destination, expected, lock_project=selected)
    assert not destination.exists()


def test_export_requires_the_independently_selected_configuration(bundle, tmp_path):
    root, _, _ = bundle
    compiler = root / 'data/toolchain/bin/lean'
    compiler.write_bytes(b'#!/bin/sh\nprintf "fixture compiler\\n"\n')
    (root / 'data/toolchain/lib/lean').mkdir(parents=True)
    project = root / 'data/project'
    write_project_configuration(project)
    selected = tmp_path / 'selected'
    write_project_configuration(selected)
    exported = env.export_environment(compiler, project, tmp_path / 'exported', lock_project=selected)
    assert exported['project_configuration'] == env.selected_project_configuration(selected)

    (selected / 'lean-toolchain').write_bytes(b'other toolchain\n')
    destination = tmp_path / 'wrong-export'
    with pytest.raises(ValueError, match='selected project configuration: lean-toolchain'):
        env.export_environment(compiler, project, destination, lock_project=selected)
    assert not destination.exists()


@pytest.mark.parametrize('mutation', ['modified', 'missing', 'extra', 'executable', 'link'])
def test_modified_or_incomplete_environment_cannot_restore(bundle, tmp_path, mutation):
    root, _, expected = bundle
    path = root / 'data/project/.lake/packages/mathlib/A.olean'
    if mutation == 'modified':
        path.write_bytes(b'substituted fixture')
    elif mutation == 'missing':
        path.unlink()
    elif mutation == 'extra':
        path.with_suffix('.so').write_bytes(b'undeclared plugin')
    elif mutation == 'executable':
        path.chmod(0o755)
    else:
        path.unlink()
        path.symlink_to('../../../../toolchain/bin/lean')
    destination = tmp_path / 'should-not-appear'
    with pytest.raises(ValueError, match='integrity mismatch'):
        env.restore_environment(root, destination, expected)
    assert not destination.exists()


def test_self_consistent_unpinned_manifest_is_not_trusted(bundle, tmp_path):
    root, manifest, expected = bundle
    (root / 'data/toolchain/bin/lean').write_bytes(b'changed compiler')
    manifest['inventory'] = env.inventory(root / 'data')
    (root / 'manifest.json').write_bytes(env.canonical(manifest))
    with pytest.raises(ValueError, match='Manifest digest mismatch'):
        env.restore_environment(root, tmp_path / 'no', expected)


def test_scicert_environment_uses_its_original_independent_pin(bundle):
    root, manifest, geolean_pin = bundle
    manifest['format'] = 'scicert-proof-environment/0.2'
    encoded = env.canonical(manifest)
    path = root / 'manifest.json'
    path.write_bytes(encoded)
    with pytest.raises(ValueError, match='Manifest digest mismatch'):
        env.load_manifest(path, geolean_pin)

    pin = env.digest(encoded)
    assert env.verify_tree(root / 'data', env.load_manifest(path, pin))['manifest_sha256'] == pin
    assert path.read_bytes() == encoded


def test_platform_mismatch_is_not_portability_evidence(bundle):
    root, manifest, _ = bundle
    manifest['platform']['system'] = 'some-other-system'
    with pytest.raises(ValueError, match='platform mismatch'):
        env.verify_tree(root / 'data', manifest)


@pytest.mark.parametrize('value', ['../escape', '/absolute', 'a/../escape', 'a//b', 'a\\b', '.', 'a/./b'])
def test_manifest_paths_are_confined(value):
    with pytest.raises(ValueError, match='Unsafe manifest path'):
        env.safe_path(value)


def test_environment_symlink_cannot_escape(bundle, tmp_path):
    root, _, _ = bundle
    outside = tmp_path / 'outside'
    outside.write_bytes(b'not in snapshot')
    (root / 'data/toolchain/bin/outside').symlink_to(outside)
    with pytest.raises(ValueError, match='Escaping environment symlink'):
        env.inventory(root / 'data')


def make_archive(tmp_path, entries):
    path = tmp_path / 'source.tar.gz'
    with tarfile.open(path, 'w:gz') as tar:
        for name, kind, value in entries:
            member = tarfile.TarInfo(name)
            if kind == 'file':
                member.size = len(value)
                tar.addfile(member, io.BytesIO(value))
            elif kind == 'symlink':
                member.type = tarfile.SYMTYPE
                member.linkname = value
                tar.addfile(member)
            else:
                member.type = tarfile.FIFOTYPE
                tar.addfile(member)
    return path, hashlib.sha256(path.read_bytes()).hexdigest()


def test_verified_source_archive_extracts_with_confined_documentation_link(tmp_path):
    archive, expected = make_archive(tmp_path, [
        ('root/README', 'file', b'hello'), ('root/docs/README', 'symlink', '../README')])
    destination = tmp_path / 'source'
    bootstrap.extract_source(archive, destination, expected)
    assert (destination / 'docs/README').read_bytes() == b'hello'
    with pytest.raises(ValueError, match='already exists'):
        bootstrap.extract_source(archive, destination, expected)


@pytest.mark.parametrize('entries', [
    [('root/../escape', 'file', b'x')],
    [('root/a', 'file', b'x'), ('another/b', 'file', b'y')],
    [('root/a', 'file', b'x'), ('root/a', 'file', b'y')],
    [('root/link', 'symlink', '../../escape')],
    [('root/link', 'symlink', '/absolute')],
    [('root/fifo', 'fifo', '')],
    [('/absolute/path', 'file', b'x')],
])
def test_source_archives_reject_unsafe_structure_before_writing(tmp_path, entries):
    archive, expected = make_archive(tmp_path, entries)
    destination = tmp_path / 'source'
    with pytest.raises(ValueError):
        bootstrap.extract_source(archive, destination, expected)
    assert not destination.exists()


def test_source_hash_mismatch_and_missing_offline_seed_fail_closed(tmp_path):
    archive, _ = make_archive(tmp_path, [('root/A.lean', 'file', b'example')])
    with pytest.raises(ValueError, match='hash mismatch'):
        bootstrap.extract_source(archive, tmp_path / 'source', '0' * 64)
    with pytest.raises(ValueError, match='Missing offline'):
        bootstrap.acquire({'name': 'not-here'}, tmp_path, tmp_path / 'empty', True)
    assert not (tmp_path / 'source').exists()


def test_fetch_timeout_terminates_the_process_group(tmp_path):
    import os
    import subprocess
    import sys
    import time
    marker = tmp_path / 'orphan-marker'
    ready = tmp_path / 'signal-handler-ready'
    child = 'import time,signal; from pathlib import Path; signal.signal(signal.SIGTERM,signal.SIG_IGN); Path(' + repr(str(ready)) + ').write_text("ready"); time.sleep(1); Path(' + repr(str(marker)) + ').write_text("orphan")'
    parent = 'import subprocess,sys,time; subprocess.Popen([sys.executable,"-c",' + repr(child) + ']); time.sleep(30)'
    with pytest.raises(subprocess.TimeoutExpired):
        bootstrap.run_cache([sys.executable, '-c', parent], tmp_path, dict(os.environ), timeout=0.3)
    assert ready.exists(), 'The adversarial child must install its signal handler before timeout'
    time.sleep(1.2)
    assert not marker.exists(), 'Timed-out cache download left an active child process'
