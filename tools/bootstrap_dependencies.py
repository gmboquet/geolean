#!/usr/bin/env python3
"""Bootstrap a new dependency project from SHA256-pinned source archives.

Never extract over an existing store. An archive seed is not a network download
or a build from first principles. Upstream compiled artifacts remain binary TCB.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import posixpath
import re
import signal
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tarfile
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
COMMIT = '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
MAX_ARCHIVE = 128 * 1024 * 1024
MAX_EXPANDED = 512 * 1024 * 1024
MODULES = [
    'Mathlib.Probability.Moments.SubGaussian',
    'Mathlib.Probability.ProbabilityMassFunction.Integrals',
    'Mathlib.Probability.Independence.Basic',
    'Mathlib.Analysis.Complex.Exponential',
    'Mathlib.Analysis.Normed.Module.Basic',
    'Mathlib.Analysis.InnerProductSpace.PiL2',
    'Mathlib.Analysis.SpecialFunctions.ExpDeriv', 'Mathlib.Tactic',
    'Mathlib.Data.Rat.BigOperators',
    'Mathlib.LinearAlgebra.FiniteDimensional.Basic',
]


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def extract_source(archive, destination, expected):
    """One root, regular files/directories and confined relative symlinks."""
    if archive.is_symlink() or not archive.is_file() or archive.stat().st_size > MAX_ARCHIVE:
        raise ValueError('Invalid source archive')
    if sha(archive) != expected:
        raise ValueError('Archive hash mismatch: ' + archive.name)
    if destination.exists() or destination.is_symlink():
        raise ValueError('Source destination already exists')
    with tarfile.open(archive, 'r:gz') as tar:
        members = tar.getmembers()
        if len(members) > 100_000 or sum(m.size for m in members) > MAX_EXPANDED:
            raise ValueError('Expanded source archive limit')
        root = None
        names = set()
        for member in members:
            path = PurePosixPath(member.name)
            if path.is_absolute() or '..' in path.parts or '\\' in member.name or not path.parts:
                raise ValueError('Unsafe archive path')
            if root is None:
                root = path.parts[0]
            if path.parts[0] != root or not (member.isfile() or member.isdir() or member.issym()):
                raise ValueError('Archive root/type mismatch')
            if member.issym():
                target = PurePosixPath(posixpath.normpath(posixpath.join(*path.parts[1:-1], member.linkname)))
                if member.linkname.startswith('/') or '\\' in member.linkname or '..' in target.parts:
                    raise ValueError('Escaping archive symlink')
            if path in names:
                raise ValueError('Duplicate archive entry')
            names.add(path)
        destination.mkdir()
        try:
            for member in members:
                parts = PurePosixPath(member.name).parts[1:]
                if not parts:
                    continue
                member.name = '/'.join(parts)
                tar.extract(member, destination, filter='data')
        except BaseException:
            shutil.rmtree(destination)
            raise


def acquire(entry, archives, seed, offline):
    archive = archives / (entry['name'] + '.tar.gz')
    if seed is not None and (seed / archive.name).is_file():
        if (seed / archive.name).is_symlink():
            raise ValueError('Source seed cannot be a symlink')
        shutil.copyfile(seed / archive.name, archive)
        origin = 'explicit-source-archive-seed'
    elif offline:
        raise ValueError('Missing offline source archive: ' + archive.name)
    else:
        repo = entry['url'].removeprefix('https://github.com/').removesuffix('.git')
        url = f'https://codeload.github.com/{repo}/tar.gz/{entry["commit"]}'
        with urllib.request.urlopen(url, timeout=120) as response, archive.open('xb') as stream:
            size = 0
            while chunk := response.read(1024 * 1024):
                size += len(chunk)
                if size > MAX_ARCHIVE:
                    raise ValueError('Source archive download limit')
                stream.write(chunk)
        origin = url
    if sha(archive) != entry['archive_sha256']:
        raise ValueError('Archive hash mismatch: ' + entry['name'])
    return dict(entry, origin=origin)


def run_cache(command, project, env, *, timeout=600):
    """Bound the administrative fetch and terminate its compiler/curl children."""
    with subprocess.Popen(command, cwd=project, env=env, start_new_session=True) as child:
        try:
            return child.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
            # The parent may exit while a descendant ignores SIGTERM. Finish the
            # entire group even when wait() already returned for the parent.
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
            raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', required=True, type=Path)
    parser.add_argument('--destination', required=True, type=Path,
                        help='New Lean project directory; must not already exist')
    parser.add_argument('--archive-seed', type=Path,
                        help='Pinned archives named mathlib.tar.gz, Cli.tar.gz, etc.')
    parser.add_argument('--offline', action='store_true', help='No downloads; source extraction only')
    parser.add_argument('--cache', action='store_true', help='Fetch upstream compiled theorem cache')
    parser.add_argument('--cache-seed', type=Path,
                        help='Optional previously downloaded upstream .ltar files; not source builds')
    args = parser.parse_args()
    tool_sha256 = sha(Path(__file__))
    destination = args.destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError('Refusing to replace an existing dependency project')
    if args.offline and args.cache:
        raise ValueError('--offline cannot fetch the upstream theorem cache')
    if args.cache_seed and not args.cache:
        raise ValueError('--cache-seed requires --cache')
    compiler = args.lean.resolve()
    version = subprocess.check_output([str(compiler), '--version'], text=True).strip()
    commit = subprocess.check_output([str(compiler), '--githash'], text=True).strip()
    if '4.24.0' not in version or commit != COMMIT:
        raise ValueError('Wrong Lean compiler')
    lock_path = ROOT / 'provenance/lean-archive-sources.json'
    lock = json.loads(lock_path.read_text())
    sources = [dict(name='mathlib', url='https://github.com/leanprover-community/mathlib4',
                    commit=lock['mathlib_commit'], archive_sha256=lock['mathlib_archive_sha256'])] + lock['dependencies']
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.geolean-bootstrap-', dir=destination.parent) as temporary:
        project = Path(temporary) / 'project'
        project.mkdir()
        shutil.copyfile(ROOT / 'bootstrap/lakefile.toml', project / 'lakefile.toml')
        shutil.copyfile(ROOT / 'lean-toolchain', project / 'lean-toolchain')
        shutil.copyfile(ROOT / 'lean/GeoLeanCache.lean', project / 'GeoLeanCache.lean')
        archives = project / '.lake/archives'
        archives.mkdir(parents=True)
        packages = project / '.lake/packages'
        packages.mkdir()
        def fetch(entry):
            result = acquire(entry, archives, args.archive_seed, args.offline)
            extract_source(archives / (entry['name'] + '.tar.gz'), packages / entry['name'], entry['archive_sha256'])
            print(json.dumps({'source_verified': entry['name']}), flush=True)
            return result
        with ThreadPoolExecutor(max_workers=8) as pool:
            records = list(pool.map(fetch, sources))
        env = {k: v for k, v in os.environ.items() if k not in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LAKE_HOME']}
        env.update(MATHLIB_NO_CACHE_ON_UPDATE='1', MATHLIB_CACHE_DIR=str(project / '.lake/theorem-cache'))
        cache_seed_files = 0
        if args.cache_seed:
            cache_directory = project / '.lake/theorem-cache'
            cache_directory.mkdir()
            for seed in sorted(args.cache_seed.glob('*.ltar')):
                if seed.is_symlink() or not re.fullmatch(r'[0-9a-f]{16}\.ltar', seed.name):
                    raise ValueError('Invalid theorem cache seed')
                shutil.copyfile(seed, cache_directory / seed.name)
                cache_seed_files += 1
        commands = []
        def run(command):
            commands.append(command)
            subprocess.run(command, cwd=project, env=env, check=True)
        lake = str(compiler.with_name('lake'))
        run([lake, 'update'])
        cache_attempts = []
        if args.cache:
            # The upstream unpacker can remove a corrupt archive without failing;
            # a second pass reacquires it. Actual replay is still required.
            successes = 0
            for attempt in range(4):
                command = [lake, 'exe', 'geoleancache', *MODULES]
                commands.append(command)
                try:
                    exit_code = run_cache(command, project, env)
                    passed = exit_code == 0
                    cache_attempts.append({'attempt': attempt + 1, 'exit_code': exit_code})
                except subprocess.TimeoutExpired:
                    cache_attempts.append({'attempt': attempt + 1, 'timeout_seconds': 600})
                    raise RuntimeError('Cache command timed out; no dependency project published')
                if passed:
                    successes += 1
                if successes >= 2:
                    break
            if successes < 2:
                raise RuntimeError('Cache retrieval failed; no dependency project published')
        report = {
            'format': 'geolean-dependency-bootstrap/0.2', 'sources_verified': True,
            'initial_dependency_store_empty': True, 'existing_store_reused': False,
            'compiler': version, 'compiler_commit': commit, 'compiler_sha256': sha(compiler),
            'source_lock_sha256': sha(lock_path), 'sources': records,
            'bootstrap_tool_sha256': tool_sha256, 'cache_attempts': cache_attempts,
            'theorem_cache_requested': args.cache, 'theorem_cache_initially_empty': not bool(cache_seed_files),
            'theorem_cache_seed_files': cache_seed_files,
            'theorem_cache_is_binary_tcb': args.cache, 'replay_established': False,
            'network_requested': not args.offline, 'commands': commands,
            'limits': ['Source pins authenticate archive bytes relative to this lock, not the publisher.',
                       'Upstream compiled artifacts are not rebuilt from source or authenticated by source hashes.',
                       'Successful cache download is not successful certificate replay.'],
        }
        (project / 'bootstrap.json').write_text(json.dumps(report, indent=2) + '\n')
        if destination.exists() or destination.is_symlink():
            raise ValueError('Bootstrap destination appeared concurrently')
        project.rename(destination)
    print(json.dumps({'destination': str(destination), 'source_count': len(records), 'replay_established': False}))


if __name__ == '__main__':
    main()
