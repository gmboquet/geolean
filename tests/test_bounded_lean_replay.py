import json
from pathlib import Path
from types import SimpleNamespace

from tools.bounded_lean_replay import BoundedLeanReplay


class Installation:
    def __init__(self, root):
        self.library_cache = root / 'current'
        self.library_cache.mkdir()
        self.compiler = root / 'lean'
        self.compiler.write_bytes(b'compiler')
        self.version = 'Lean test'

    def environment(self):
        return {}


def run_compiler(source, output, stdout=''):
    def run(command, **kwargs):
        Path(command[command.index('-o') + 1]).write_bytes(b'compiled:' + source.read_bytes())
        return SimpleNamespace(returncode=0, stdout=stdout, stderr='')
    return run


def test_replay_cache_reuses_only_identical_source_and_environment(tmp_path, monkeypatch):
    source_dir = tmp_path / 'source'
    source_dir.mkdir()
    source = source_dir / 'Example.lean'
    source.write_text('example')
    installation = Installation(tmp_path)
    cache = tmp_path / 'cache'
    monkeypatch.setattr('tools.bounded_lean_replay.subprocess.run', run_compiler(source, installation.library_cache / 'Example.olean'))

    first = BoundedLeanReplay(installation, cache, 'sha256:environment')
    initial = first.compile(source_dir, 'Example', 60)
    assert initial['outcome'] == 'ACCEPTED'
    assert initial['replay_cache_hit'] is False
    assert first.receipt()['fresh_compilations'] == 1

    second = BoundedLeanReplay(installation, cache, 'sha256:environment')
    retained = second.compile(source_dir, 'Example', 60)
    assert retained['replay_cache_hit'] is True
    assert retained['elapsed_seconds'] == initial['elapsed_seconds']
    assert (installation.library_cache / 'Example.olean').read_bytes() == b'compiled:example'
    assert second.receipt()['cache_hits'] == 1

    source.write_text('changed')
    third = BoundedLeanReplay(installation, cache, 'sha256:environment')
    changed = third.compile(source_dir, 'Example', 60)
    assert changed['replay_cache_hit'] is False
    assert third.receipt()['fresh_compilations'] == 1

    fourth = BoundedLeanReplay(installation, cache, 'sha256:different')
    different = fourth.compile(source_dir, 'Example', 60)
    assert different['replay_cache_hit'] is False


def test_replay_cache_rejects_tampered_object(tmp_path, monkeypatch):
    source_dir = tmp_path / 'source'
    source_dir.mkdir()
    source = source_dir / 'Example.lean'
    source.write_text('example')
    installation = Installation(tmp_path)
    cache = tmp_path / 'cache'
    monkeypatch.setattr('tools.bounded_lean_replay.subprocess.run', run_compiler(source, installation.library_cache / 'Example.olean'))
    BoundedLeanReplay(installation, cache, 'sha256:environment').compile(source_dir, 'Example', 60)

    object_path = next((cache / 'objects').glob('*.olean'))
    object_path.write_bytes(b'tampered')
    replay = BoundedLeanReplay(installation, cache, 'sha256:environment')
    result = replay.compile(source_dir, 'Example', 60)
    assert result['replay_cache_hit'] is False
    assert replay.receipt()['cache_hits'] == 0
    assert replay.receipt()['fresh_compilations'] == 1


def test_replay_cache_persists_real_compile_record(tmp_path, monkeypatch):
    source_dir = tmp_path / 'source'
    source_dir.mkdir()
    (source_dir / 'Example.lean').write_text('example')
    installation = Installation(tmp_path)
    cache = tmp_path / 'cache'
    monkeypatch.setattr('tools.bounded_lean_replay.subprocess.run', run_compiler(source_dir / 'Example.lean', installation.library_cache / 'Example.olean'))
    BoundedLeanReplay(installation, cache, 'sha256:environment').compile(source_dir, 'Example', 60)
    saved = json.loads(next((cache / 'records').glob('*.json')).read_text())
    assert saved['environment_manifest_sha256'] == 'sha256:environment'
    assert saved['record']['source_sha256'].startswith('sha256:')
    assert saved['object_sha256'].startswith('sha256:')
