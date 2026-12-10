#!/usr/bin/env python3
"""Trace source imports to modules indexed under physical law families.

Reads every tracked file under lean/ using the pinned Lean header parser.
The default report covers modules outside the built GeoLean import closure.
Use --module NAME for a path to each law family, or --all-outside for JSONL.
Importing a module makes its declarations available; it does not show that
a particular theorem uses them or that the source body typechecks.
"""

import argparse
from collections import Counter, defaultdict, deque
import json
from pathlib import Path
import subprocess

from inspect_theorem_premises import AGGREGATE_MODULES, IMPORTS, REPO, lean_messages, tracked_sources
from physical_basis import PHYSICAL_SCOPES


def read_headers(repo, modules):
    names = sorted(modules)
    paths = ['lean/' + name.replace('.', '/') + '.lean' for name in names]
    result = subprocess.run(['lake', 'env', 'lean', '--deps-json', '--stdin'],
                            cwd=repo, input='\n'.join(paths) + '\n',
                            capture_output=True, text=True, check=True)
    imports = {}
    errors = {}
    for name, header in zip(names, json.loads(result.stdout)['imports'], strict=True):
        if header.get('errors') or header.get('result') is None:
            errors[name] = header.get('errors') or ['missing parsed header']
            imports[name] = []
        else:
            # Lean's module header includes the implicit Init import where applicable.
            imports[name] = [i['module'] for i in header['result']['imports']]
    return imports, errors


def law_modules(repo):
    catalog = json.loads((repo / 'provenance/earth-challenge/proof_relationship_catalog.json').read_bytes())
    roots = defaultdict(set)
    for name, node in catalog['nodes'].items():
        if node['kind'] == 'fundamental_law':
            for module in node['lean_modules']:
                roots[module].add(name)
    for _, _, _, certificate, law in PHYSICAL_SCOPES.values():
        roots[certificate.rsplit('.', 1)[0]].add(law)
    return roots


def trace(name, imports, errors, roots, project_prefixes):
    paths = {name: [name]}
    queue = deque([name])
    law_paths = {}
    unreadable = set()
    missing = set()
    while queue:
        current = queue.popleft()
        if current in errors:
            unreadable.add(current)
            continue
        for law in sorted(roots.get(current, ())):
            law_paths.setdefault(law, paths[current])
        for dep in sorted(imports[current]):
            if dep in paths:
                continue
            if dep in imports:
                paths[dep] = [*paths[current], dep]
                queue.append(dep)
            elif dep.split('.')[0] in project_prefixes:
                missing.add(dep)
    return {
        'module': name, 'source_header_errors': errors.get(name, []),
        'imports_in_lean_header': imports[name],
        'unresolved_project_imports': sorted(missing),
        'reachable_unreadable_headers': sorted(unreadable),
        'paths_to_indexed_physical_law_modules': law_paths,
        'scope': 'source_import_reachability',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=REPO)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--module', metavar='MODULE')
    group.add_argument('--all-outside', action='store_true')
    args = parser.parse_args()
    try:
        [(tag, aggregate)] = lean_messages(args.repo, IMPORTS + AGGREGATE_MODULES)
        if tag != 'geolean-aggregate' or 'GeoLean' not in aggregate:
            raise ValueError('missing aggregate module inventory')
        modules = tracked_sources(args.repo)
        imports, errors = read_headers(args.repo, modules)
        roots = law_modules(args.repo)
        project_prefixes = {m.split('.')[0] for m in modules} | {'SciCert'}
        outside = modules - set(aggregate)
        if args.module:
            if args.module not in modules:
                raise ValueError(f'unknown tracked source module {args.module}')
            row = trace(args.module, imports, errors, roots, project_prefixes)
            row['in_built_aggregate'] = args.module in aggregate
            print(json.dumps(row, sort_keys=True, indent=2))
            return
        reached = Counter()
        total_reaching = incomplete = without_project_inputs = 0
        for name in sorted(outside):
            row = trace(name, imports, errors, roots, project_prefixes)
            reached.update(row['paths_to_indexed_physical_law_modules'].keys())
            total_reaching += bool(row['paths_to_indexed_physical_law_modules'])
            incomplete += bool(row['unresolved_project_imports'] or row['reachable_unreadable_headers'])
            without_project_inputs += (name not in errors and
                                       not any(i.split('.')[0] in project_prefixes for i in imports[name]))
            if args.all_outside:
                print(json.dumps(row, sort_keys=True))
        if not args.all_outside:
            print(json.dumps({
                'format': 'geolean-source-import-coverage/1', 'tracked_source_headers': len(imports),
                'unreadable_headers': errors, 'outside_aggregate_source_modules': len(outside),
                'indexed_law_modules': len(roots),
                'indexed_law_modules_outside_aggregate': sorted(roots.keys() - set(aggregate)),
                'outside_reaching_indexed_law_module': total_reaching,
                'outside_without_observed_path_to_indexed_law_module': len(outside) - total_reaching,
                'outside_without_direct_project_import': without_project_inputs,
                'outside_with_unresolved_project_import_or_header': incomplete,
                'outside_modules_reaching_each_indexed_law': reached,
                'scope': 'Tracked source imports only. See --module for a witness path and outstanding imports.',
            }, sort_keys=True, indent=2))
    except (OSError, subprocess.CalledProcessError, KeyError, ValueError) as exc:
        parser.exit(1, f'{parser.prog}: {exc}\n')


if __name__ == '__main__':
    main()
