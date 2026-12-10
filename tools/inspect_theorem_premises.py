#!/usr/bin/env python3
"""Inspect public theorem signatures in the built GeoLean library.

First run `lake build GeoLean GeoLean.Proof.EarthChallengeTheoremAudit`.
Use --theorem NAME for an individual theorem, --all-theorems for JSONL,
or --uninspected-modules for tracked Lean sources outside the aggregate.
"""

import argparse
import json
from pathlib import Path
import subprocess

from physical_basis import PHYSICAL_SCOPES


REPO = Path(__file__).resolve().parents[1]
AGGREGATE_MODULES = '''run_cmd do
  let env ← Lean.getEnv
  let mut closure : Lean.NameSet := {}
  -- Imports precede their consumers in the module header. Walk backward
  -- from the aggregate even when administrative modules are also loaded.
  closure := closure.insert `GeoLean
  for i in (List.range env.header.modules.size).reverse do
    let some mod := env.header.modules[i]? | continue
    if closure.contains mod.module then
      for dep in env.header.moduleData[i]!.imports do
        closure := closure.insert dep.module
  let modules := closure.toList.filter (fun n => (`GeoLean).isPrefixOf n)
  Lean.logInfo m!"geolean-aggregate {(Lean.toJson (modules.map Lean.Name.toString)).compress}"
'''
IMPORTS = 'import GeoLean\nimport Lean\n'
AUDIT_IMPORT = 'import GeoLean.Proof.EarthChallengeTheoremAudit\n'


def lean_messages(repo, driver):
    result = subprocess.run(['lake', 'env', 'lean', '-t', '0', '--json', '--stdin'],
                            cwd=repo, input=driver, text=True, capture_output=True)
    if result.returncode:
        raise ValueError((result.stderr + result.stdout)[-4000:])
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message['severity'] != 'information':
            raise ValueError(message['data'])
        tag, payload = message['data'].split(' ', 1)
        yield tag, json.loads(payload)


def tracked_sources(repo):
    paths = subprocess.check_output(['git', 'ls-files', '-z', '--', 'lean/*.lean'], cwd=repo)
    return {'.'.join(Path(p.decode()).relative_to('lean').with_suffix('').parts)
            for p in paths.split(b'\0') if p}


def report(repo, args):
    # The closure and theorem inventory come from the same Lean environment.
    imports = IMPORTS if args.uninspected_modules else IMPORTS + AUDIT_IMPORT
    driver = imports + AGGREGATE_MODULES
    laws = sorted({scope[1] for scope in PHYSICAL_SCOPES.values()})
    if not args.uninspected_modules:
        driver += f'#geolean_premises "" tracing [{", ".join(laws)}]\n'
    messages = iter(lean_messages(repo, driver))
    tag, module_names = next(messages, (None, []))
    if tag != 'geolean-aggregate' or 'GeoLean' not in module_names:
        raise ValueError('missing live aggregate module list')
    aggregate = set(module_names)
    tracked = tracked_sources(repo)
    uninspected = sorted(tracked - aggregate)
    if args.uninspected_modules:
        return {'status': 'outside_inspected_aggregate', 'modules': uninspected}

    names = set()
    emitting_modules = set()
    prop_binders = other_binders = without_binders = with_prop_binders = 0
    kinds = ('direct_type', 'direct_proof', 'via_project_declaration')
    counts = {law: dict.fromkeys((*kinds, 'any_reference'), 0) for law in laws}
    with_law = 0
    selected = None
    saw_modules = False
    for tag, row in messages:
        if tag == 'geolean-modules':
            if saw_modules or not aggregate <= set(row):
                raise ValueError('inconsistent module inventories in the Lean import environment')
            saw_modules = True
            continue
        if tag != 'geolean-premises':
            raise ValueError(f'unexpected Lean message {tag}')
        if row['module'] not in aggregate:
            continue
        name = row['theorem']
        if name in names:
            raise ValueError(f'duplicate theorem {name}')
        names.add(name)
        emitting_modules.add(row['module'])
        references = row['law_references']
        if set(references) != set(kinds):
            raise ValueError(f'incomplete physical-law references for {name}')
        seen = set()
        for kind, members in references.items():
            if len(members) != len(set(members)) or not set(members) <= counts.keys():
                raise ValueError(f'invalid physical-law references for {name}')
            for law in members:
                counts[law][kind] += 1
            seen.update(members)
        for law in seen:
            counts[law]['any_reference'] += 1
        with_law += bool(seen)
        props = sum(b['proposition'] for b in row['binders'])
        prop_binders += props
        other_binders += len(row['binders']) - props
        without_binders += not row['binders']
        with_prop_binders += props > 0
        if name == args.theorem:
            selected = row
        if args.all_theorems:
            print(json.dumps(row, ensure_ascii=False, sort_keys=True))
    if not saw_modules or not names:
        raise ValueError('empty theorem or module inventory')
    if args.theorem is not None:
        if selected is None:
            raise ValueError(f'no such public theorem in the aggregate: {args.theorem}')
        return selected

    return {
        'format': 'geolean-aggregate-theorem-premises/1',
        'tracked_sources_under_lean': len(tracked),
        'imported_geolean_modules': len(aggregate),
        'imported_modules_without_tracked_source': sorted(aggregate - tracked),
        'imported_modules_with_public_theorems': len(emitting_modules),
        'tracked_source_modules_outside_aggregate_uninspected': len(uninspected),
        'law_references_by_constant': counts,
        'theorems_reaching_reviewed_law_constants': with_law,
        'theorems_without_references_to_reviewed_law_constants': len(names) - with_law,
        'public_theorems': len(names), 'theorems_without_top_level_binders': without_binders,
        'theorems_with_proposition_binders': with_prop_binders,
        'theorems_with_only_nonproposition_binders': len(names) - with_prop_binders - without_binders,
        'proposition_binders': prop_binders, 'nonproposition_binders': other_binders,
        'scope': 'Public theorem signatures in import GeoLean. Structures, subtypes, definitions '
                 'and conclusions can carry further conditions. Kernel references in types, proofs and through project declarations can overlap. '
                 'A reference does not establish a law-only derivation.',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=REPO, help='GeoLean checkout with built aggregate and audit helper')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--theorem', metavar='NAME')
    group.add_argument('--all-theorems', action='store_true')
    group.add_argument('--uninspected-modules', action='store_true')
    args = parser.parse_args()
    try:
        result = report(args.repo, args)
        if not args.all_theorems:
            print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
    except (OSError, subprocess.CalledProcessError, KeyError, ValueError) as exc:
        parser.exit(1, f'{parser.prog}: {exc}\n')


if __name__ == '__main__':
    main()
