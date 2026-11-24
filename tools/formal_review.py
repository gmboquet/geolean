#!/usr/bin/env python3
"""Measure selected named Lean declarations and the imports used for their audit."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.codec import decode, raw_digest  # noqa: E402
from geolean.core.lean_audit import audit  # noqa: E402
from geolean.core.proof_environment import file_hash, load_manifest, verify_tree  # noqa: E402

ROLES = {'mathematical', 'numerical', 'statistical', 'domain'}
CONFIGURATION = ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')
MAX_SELECTION_BYTES = 32768
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
SHA256 = re.compile(r'sha256:[0-9a-f]{64}')
OBSERVATION_PREFIX = 'GEOLEAN_REVIEW '
OBSERVATION_COMMANDS = r'''
open Lean Elab Command

elab "#reviewDeclaration " target:ident : command => do
  let name := target.getId
  let some origin ← findModuleOf? name | throwError "declaration has no imported origin"
  let position ← liftIO (findOLean origin)
  let row := Json.mkObj [("declaration", .str name.toString),
    ("module", .str origin.toString), ("object", .str position.toString)]
  liftIO (IO.println ("GEOLEAN_REVIEW " ++ row.compress))

elab "#reviewImports" : command => do
  for name in (← getEnv).allImportedModuleNames do
    let position ← liftIO (findOLean name)
    let row := Json.mkObj [("module", .str name.toString), ("object", .str position.toString)]
    liftIO (IO.println ("GEOLEAN_REVIEW " ++ row.compress))
'''


def measure(path):
    if not path.is_file() or path.is_symlink():
        raise ValueError(f'Missing regular review input: {path}')
    return {'bytes': path.stat().st_size, 'sha256': file_hash(path)}


def selected_review(path, expected):
    with path.open('rb') as source:
        raw = source.read(MAX_SELECTION_BYTES + 1)
    if len(raw) > MAX_SELECTION_BYTES:
        raise ValueError('Formal review selection exceeds its byte limit')
    if raw_digest(raw) != expected:
        raise ValueError('Formal review selection digest mismatch')
    selection = decode(raw)
    if type(selection) is not dict or set(selection) != {'format', 'configuration', 'axiom_driver_sha256',
                                                         'owned_import_inventory_sha256', 'roles'}:
        raise ValueError('Invalid formal review selection')
    if selection['format'] != 'geolean-formal-review-selection/1':
        raise ValueError('Unsupported formal review selection')
    configuration = selection['configuration']
    if (type(configuration) is not dict or set(configuration) != set(CONFIGURATION)
        or any(type(pin) is not str or not SHA256.fullmatch(pin) for pin in configuration.values())
        or any(type(selection[key]) is not str or not SHA256.fullmatch(selection[key])
               for key in ('axiom_driver_sha256', 'owned_import_inventory_sha256'))):
        raise ValueError('Invalid selected project configuration, axiom driver or import inventory')
    rows = selection['roles']
    if type(rows) is not list or len(rows) != len(ROLES):
        raise ValueError('Formal review requires all four selected roles')
    for row in rows:
        if (type(row) is not dict or set(row) != {'role', 'declaration', 'module', 'source_sha256'}
            or any(type(value) is not str for value in row.values()) or row['role'] not in ROLES
            or not NAME.fullmatch(row['declaration']) or not NAME.fullmatch(row['module'])
            or not row['module'].startswith('GeoLean.') or not SHA256.fullmatch(row['source_sha256'])):
            raise ValueError('Invalid formal review declaration or module')
    if {row['role'] for row in rows} != ROLES or len({row['declaration'] for row in rows}) != len(ROLES):
        raise ValueError('Formal review contains a missing or duplicate role or declaration')
    return selection


def observation_rows(diagnostics):
    imports, declarations = {}, {}
    for line in diagnostics.splitlines():
        if not line.startswith(OBSERVATION_PREFIX):
            continue
        row = json.loads(line.removeprefix(OBSERVATION_PREFIX))
        table, key = (declarations, 'declaration') if 'declaration' in row else (imports, 'module')
        if row[key] in table:
            raise ValueError(f'Duplicate native review observation: {row[key]}')
        table[row[key]] = row
    return imports, declarations


def measure_import(module, observation, project, bundle_data, approved):
    if not NAME.fullmatch(module):
        raise ValueError(f'Invalid imported module name: {module}')
    stem = Path(*module.split('.'))
    actual = (project / observation['object']).resolve()
    owned_object = project / '.lake/build/lib/lean' / stem.with_suffix('.olean')
    if actual == owned_object:
        source = project / 'lean' / stem.with_suffix('.lean')
        return {'kind': 'owned', 'source': {'path': str(source.relative_to(project)), **measure(source)},
                'object': {'path': str(owned_object.relative_to(project)), **measure(actual)}}

    if actual.is_relative_to(bundle_data / 'toolchain/lib/lean'):
        identity = actual.relative_to(bundle_data)
        source_root = Path('toolchain/src/lean')
        if stem.parts[0] == 'Lake':
            source_root /= 'lake'
        source_identity = source_root / stem.with_suffix('.lean')
        source = bundle_data / source_identity
    else:
        dependency_roots = project / '.lake/packages', bundle_data / 'project/.lake/packages'
        dependency_root = next((root for root in dependency_roots if actual.is_relative_to(root)), None)
        if dependency_root is None:
            raise ValueError(f'Import is outside the selected project and measured bundle: {module}')
        relative = actual.relative_to(dependency_root)
        identity = Path('project/.lake/packages') / relative
        source_identity = Path('project/.lake/packages') / relative.parts[0] / stem.with_suffix('.lean')
        source = dependency_root / relative.parts[0] / stem.with_suffix('.lean')

    def verified(path, inventory_name):
        original = measure(path)
        selection = approved.get(inventory_name.as_posix(), {})
        if selection.get('type') != 'file' or any(selection.get(key) != value for key, value in original.items()):
            raise ValueError(f'Import identity differs from the approved bundle: {inventory_name}')
        return {'path': inventory_name.as_posix(), **original}

    return {'kind': 'measured-binary-tcb', 'source': verified(source, source_identity),
            'object': verified(actual, identity)}


def owned_import_digest(measured):
    owned = {module: row for module, row in measured.items() if row['kind'] == 'owned'}
    return raw_digest(json.dumps(owned, sort_keys=True, separators=(',', ':')).encode('ascii'))


def run_review(project, bundle, manifest_pin, selection_path, selection_pin, destination):
    selection = selected_review(selection_path, selection_pin)
    rows = selection['roles']
    project, bundle, destination = project.resolve(), bundle.resolve(), destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError('Formal review destination already exists')
    if destination.resolve().is_relative_to(bundle):
        raise ValueError('Formal review destination must be outside the measured bundle')
    manifest = load_manifest(bundle / 'manifest.json', manifest_pin)
    data = bundle / 'data'
    verify_tree(data, manifest)
    configuration = {name: measure(project / name) for name in CONFIGURATION}
    if {name: identity['sha256'] for name, identity in configuration.items()} != selection['configuration']:
        raise ValueError('Formal review project configuration mismatch')
    audit_driver = project / 'tests/lean/AxiomAudit.lean'
    driver = measure(audit_driver)
    if driver['sha256'] != selection['axiom_driver_sha256']:
        raise ValueError('Formal review axiom driver mismatch')
    retained = set(re.findall(r'^#print axioms (\S+)', audit_driver.read_text(), re.MULTILINE))
    names = [row['declaration'] for row in rows]
    if not set(names) <= retained:
        raise ValueError('Selected declaration is absent from the standard axiom audit')

    modules = sorted({row['module'] for row in rows})
    commands = ['import Lean', *(f'import {module}' for module in modules), OBSERVATION_COMMANDS, '#reviewImports']
    for name in names:
        commands.extend((f'#reviewDeclaration {name}', f'#check @{name}', f'#print axioms {name}'))
    source = '\n'.join(commands) + '\n'
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.geolean-formal-review-', dir=destination.parent) as temporary:
        staging = Path(temporary) / 'review'
        staging.mkdir()
        probe = staging / 'Review.lean'
        proof_object = staging / 'Review.olean'
        probe.write_text(source, encoding='utf-8')
        compiler = data / manifest['compiler']['relative_path']
        libraries = [project / '.lake/build/lib/lean']
        libraries.extend(sorted((data / 'project/.lake/packages').glob('*/.lake/build/lib/lean')))
        environment = {'PATH': str(compiler.parent), 'LEAN_PATH': os.pathsep.join(map(str, libraries)), 'LANG': 'C'}
        result = subprocess.run(
            [str(compiler), '-j', '1', '--tstack=65536', f'--root={staging}', '-o', str(proof_object), str(probe)],
            cwd=project, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8', timeout=180,
        )
        diagnostics = result.stdout
        if result.returncode:
            raise ValueError('Formal review compiler rejected the generated audit: ' + diagnostics[-4000:])
        imports, declarations = observation_rows(diagnostics)
        named = audit(diagnostics, names)
        if set(declarations) != set(names) or not all(item['passed'] for item in named.values()):
            raise ValueError('Formal review declaration or axiom observation is incomplete')
        for row in rows:
            name = row['declaration']
            observed = declarations[name]
            module = row['module']
            if imports.get(module) is None or observed['module'] != module or observed['object'] != imports[module]['object']:
                raise ValueError(f'Declaration origin mismatch: {name}')
        measured = {module: measure_import(module, item, project, data, manifest['inventory'])
                    for module, item in sorted(imports.items())}
        owned_pin = owned_import_digest(measured)
        if owned_pin != selection['owned_import_inventory_sha256']:
            raise ValueError('Formal review owned import inventory mismatch')
        checked_rows = []
        for row in rows:
            name = row['declaration']
            origin = measured[row['module']]
            if origin['kind'] != 'owned' or origin['source']['sha256'] != row['source_sha256']:
                raise ValueError(f'Declaration source identity mismatch: {name}')
            signature = re.search(r'^@?' + re.escape(name) + r' : .*?(?=^\x27' + re.escape(name) + r'\x27 )',
                                  diagnostics, re.MULTILINE | re.DOTALL)
            if signature is None:
                raise ValueError(f'Missing named declaration statement: {name}')
            checked_rows.append({**row, **origin, 'statement': signature.group().strip(), 'axioms': named[name]})
        verify_tree(data, manifest)
        if measure(audit_driver) != driver or any(measure(project / name) != value for name, value in configuration.items()):
            raise ValueError('Selected formal review project inputs changed')
        (staging / 'diagnostics.log').write_text(diagnostics, encoding='utf-8')
        inventory = staging / 'imports.json'
        inventory.write_text(json.dumps(measured, sort_keys=True, indent=2) + '\n')
        report = {
            'format': 'geolean-formal-review/1', 'selection_sha256': selection_pin, 'environment_sha256': manifest_pin,
            'compiler': measure(compiler), 'configuration': configuration, 'standard_axiom_driver': driver,
            'roles': checked_rows, 'import_inventory': {'modules': len(measured), **measure(inventory)},
            'owned_import_inventory_sha256': owned_pin,
            'audit_source': measure(probe), 'audit_object': measure(proof_object),
            'diagnostics': measure(staging / 'diagnostics.log'),
        }
        (staging / 'review.json').write_text(json.dumps(report, sort_keys=True, indent=2) + '\n')
        if destination.exists() or destination.is_symlink():
            raise ValueError('Formal review destination appeared concurrently')
        staging.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path, required=True, help='Frozen project with the selected modules already built')
    parser.add_argument('--bundle', type=Path, required=True)
    parser.add_argument('--expected-manifest', required=True)
    parser.add_argument('--selection', type=Path, required=True)
    parser.add_argument('--expected-selection', required=True)
    parser.add_argument('--destination', type=Path, required=True)
    args = parser.parse_args()
    try:
        run_review(args.project, args.bundle, args.expected_manifest, args.selection, args.expected_selection, args.destination)
    except (ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    main()
