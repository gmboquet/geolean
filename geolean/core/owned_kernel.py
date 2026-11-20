"""Shared process, source, identity and axiom checks for owned proof templates.

Internal callers supply fixed verifier-owned Lean generators. Bundle strings
are data, never proof source. This module does not authorize producer Lean code.
"""
from importlib.resources import files
from pathlib import Path
import re
import subprocess
import time

from .budget import Budget
from .codec import raw_digest
from .errors import VerificationError, require
from .identity import build_identity, registry_identity
from .lean_audit import audit
from .lean_bridge import LeanInstallation, CHECKER_STACK_KIB, require_compiler_success
from .owned_library import ordered_imports, owned_library, retain_library
from .store import ContentStore

PACKAGE = Path(str(files('geolean'))).resolve()


def check_owned_source(installation, modules, method_names, input_names,
                       generated, proof_source, budget: Budget, helpers=(), *, source_limit=100_000):
    require(isinstance(installation, LeanInstallation), 'UNSUPPORTED_LEAN_BACKEND')
    require(type(input_names) in (list, tuple) and bool(input_names)
            and all(type(name) is str and re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', name)
                    for name in input_names)
            and len(set(input_names)) == len(input_names), 'INPUT_AXIOM_POLICY',
            'A replay must name its input declarations for axiom auditing')
    generated = generated.encode('utf-8')
    require(len(generated) <= source_limit, 'KERNEL_SOURCE_BYTE_LIMIT')
    path = Path(proof_source)
    require(path.suffix == '.lean', 'PROOF_SOURCE_PATH')
    object_path = path.with_suffix('.olean')
    require(not path.exists() and not path.is_symlink() and
            not object_path.exists() and not object_path.is_symlink(), 'PROOF_OUTPUT_EXISTS')
    checker, registry = build_identity(), registry_identity()
    modules = ordered_imports(installation, modules, budget)
    names = [str(Path(*m.split('.')).with_suffix('.lean')) for m in modules]
    sources = {name: raw_digest((installation.sources/name).read_bytes()) for name in names}
    helper_paths = {Path(p).resolve() for p in helpers} | {
        Path(__file__).resolve(), PACKAGE/'core/lean_bridge.py', PACKAGE/'core/lean_audit.py',
        PACKAGE/'core/owned_library.py'}
    helper_hashes = {'geolean/'+str(p.relative_to(PACKAGE)): raw_digest(p.read_bytes()) for p in helper_paths}
    compiled = []
    started = time.monotonic()
    store = None

    def remaining():
        budget.tick()
        seconds = budget.limits.seconds - (time.monotonic()-budget.started)
        require(seconds > 0, 'TIME_LIMIT')
        return min(seconds, installation.timeout)

    with installation.session(budget), owned_library(installation, modules, method_names, budget) as library:
        compiled = library.records
        method_audits = library.audits
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(generated)
        command = installation.proof_command('-o', str(object_path.resolve()), str(path.resolve()))
        try:
            result, measurement = installation.run_compiler(command, cwd=path.parent, timeout=remaining(), kind='input')
        except subprocess.TimeoutExpired as exc:
            raise VerificationError('TIME_LIMIT', 'Input kernel replay exceeded budget') from exc
        diagnostic = result.stdout+result.stderr
        # A rejected input is not authority to reuse a changed checker or method
        # cohort. Validate every identity before classifying the compiler result.
        require(path.read_bytes() == generated, 'PROOF_SOURCE_CHANGED')
        require(all(raw_digest((installation.sources/name).read_bytes()) == sha for name, sha in sources.items()), 'METHOD_SOURCE_CHANGED')
        require(all(raw_digest((PACKAGE/name.removeprefix('geolean/')).read_bytes()) == sha
                    for name, sha in helper_hashes.items()), 'REPLAY_HELPER_CHANGED')
        require(build_identity() == checker and registry_identity() == registry, 'CHECKER_SOURCE_CHANGED')
        require_compiler_success(result.returncode,diagnostic,'INPUT_KERNEL_REJECTED')
        input_audits = audit(diagnostic, input_names)
        require(all(a['passed'] for a in input_audits.values()), 'INPUT_AXIOM_POLICY')
        require(object_path.is_file() and not object_path.is_symlink(), 'KERNEL_OBJECT_MISSING')
        proof_object = object_path.read_bytes()
        if installation.artifact_directory is not None:
            store = ContentStore(installation.artifact_directory)
            retain_library(installation, library, store, budget)
        budget.tick()
    if store is None:
        source_sha256, object_sha256 = raw_digest(generated), raw_digest(proof_object)
    else:
        source_sha256 = store.put_attachment(generated)
        object_sha256 = store.put_attachment(proof_object)
    return {
        'accepted': True, 'kernel_checked': True, 'per_input_kernel_proof': True,
        'checker_build': checker, 'registry': registry, 'package_origin': str(PACKAGE),
        'method_sources': sources, 'helper_sources': helper_hashes,
        'method_compilations': compiled, 'method_audits': method_audits,
        'owned_library': library.receipt,
        'input_audits': input_audits, 'input_diagnostics': diagnostic,
        'input_command': {
            'compiler_sha256': installation.compiler_digest,
            'arguments': [*command[1:-2], '<proof-object>', '<proof-source>'],
            'returncode': result.returncode,
        },
        'proof_source_sha256': source_sha256,
        'proof_object_sha256': object_sha256,
        'proof_environment': installation.proof_environment.receipt(),
        'elapsed_seconds': round(time.monotonic()-started, 3),
        'checker_threads':1, 'checker_stack_kib':CHECKER_STACK_KIB,
        **({'compiler_execution_sha256': measurement} if measurement is not None else {}),
    }
