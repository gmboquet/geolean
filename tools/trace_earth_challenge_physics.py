#!/usr/bin/env python3
"""Trace retained Earth Challenge route obligations to catalog leaves, offline.

The default JSON summary covers every source row, including excluded and
unrouted sources. --source ID explains its branches, --node ID gives a path
to each terminal, and --all-sources emits one JSON record per source.
Route edges describe prerequisites. They supply no evidence of discharge.
"""

import argparse
from collections import Counter, deque
from functools import cache
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
from pathlib import Path


CATALOG_DIR = Path(__file__).resolve().parents[1] / 'provenance/earth-challenge'
ALTERNATIVES = 'ALTERNATIVES_REQUIRE_SOURCE_SELECTION'
PARTIAL = 'JOINT_PARTIAL_SOURCE_ROUTE'
WORKFLOW = 'ORIGINAL_PAGE_REVIEWED_PARTIAL_WORKFLOW_ROUTE'
UNROUTED = 'NO_ROUTE_SELECTED'
EXCLUDED = 'NO_STANDALONE_PAPER_THEORY'


def terminal_kind(node):
    """Use catalog kind AND proof scope: e.g. the Standard Model is unimplemented."""
    kind = node['kind']
    if kind == 'fundamental_law':
        status = node['formalization_status']
        return {
            'STARTING_PHYSICS_LAW_ASSUMED': 'assumed_physical_laws',
            'SCOPED_LEAN_SUBCLAIM': 'physical_law_families_with_scoped_results',
            'UNIMPLEMENTED': 'unimplemented_physical_laws',
        }[status]
    if kind == 'paper_assumption':
        return 'source_inputs'
    if kind in {'mathematical_bridge', 'numerical_method'}:
        return 'mathematical_or_method_leaves'
    return 'other_terminal_obligations'


class DependencyGraph:
    def __init__(self, catalog):
        self.nodes = catalog['nodes']
        self.closures = {}
        graph = {key: node['requires'] for key, node in self.nodes.items()}
        for key, deps in graph.items():
            if len(set(deps)) != len(deps) or set(deps) - graph.keys():
                raise ValueError(f'{key}: duplicate or unknown prerequisite')
        for key in TopologicalSorter(graph).static_order():
            self.closures[key] = frozenset({key}).union(
                *(self.closures[child] for child in graph[key]))
        self.terminals = {key: terminal_kind(node) for key, node in self.nodes.items()
                          if not node['requires']}
        # Several thousand source rows share each topic-level graph.
        self.describe = cache(self._describe)

    def _describe(self, roots):
        closure = frozenset().union(*(self.closures[root] for root in roots))
        leaves = {}
        for key in sorted(closure & self.terminals.keys()):
            leaves.setdefault(self.terminals[key], []).append(key)
        return {
            'roots': list(roots),
            'leaves': leaves,
            'unimplemented_nodes': sorted(
                key for key in closure if self.nodes[key]['formalization_status'] == 'UNIMPLEMENTED'),
            'partial_math_or_physics_nodes': sorted(
                key for key in closure if self.nodes[key]['formalization_status']
                in {'SHARED_BRIDGE_PARTIAL', 'SCOPED_LEAN_SUBCLAIM'}),
        }

    def trace_node(self, root):
        if root not in self.nodes:
            raise ValueError(f'unknown catalog node {root}')
        paths = {root: [root]}
        queue = deque([root])
        while queue:
            key = queue.popleft()
            for child in sorted(self.nodes[key]['requires']):
                if child not in paths:
                    paths[child] = [*paths[key], child]
                    queue.append(child)
        return {
            'node': root, 'catalog_record': self.nodes[root], **self.describe((root,)),
            'one_path_to_each_leaf': {k: paths[k] for k in sorted(paths) if k in self.terminals},
        }


def source_roots(row, catalog):
    sid = row['source_id']
    routes = row['route_ids']
    specific = row['source_checked_partial_specific_dependency_ids']
    semantics = row['route_selection_semantics']
    nodes = catalog['nodes']
    if len(routes) != len(set(routes)) or any(
        r not in nodes or nodes[r]['kind'] != 'paper_route' for r in routes
    ):
        raise ValueError(f'{sid}: invalid route list')
    if len(specific) != len(set(specific)) or any(
        k not in nodes or nodes[k]['kind'] == 'paper_route' for k in specific
    ):
        raise ValueError(f'{sid}: invalid source-specific dependencies')
    partial = catalog['source_checked_partial_route_overrides']
    reviewed = catalog['source_reviewed_eligible_workflow_routes']
    if sid in partial:
        expected = (PARTIAL, partial[sid], catalog['source_checked_partial_specific_dependency_overrides'][sid])
    elif sid in reviewed:
        expected = (WORKFLOW, reviewed[sid]['routes'], reviewed[sid]['dependencies'])
    elif sid in catalog['source_reviewed_workflow_exclusions']:
        expected = (EXCLUDED, [], [])
    elif semantics == UNROUTED:
        expected = (UNROUTED, [], [])
    else:
        expected = (ALTERNATIVES, routes, [])
    if (semantics, routes, specific) != expected or (
        not routes and semantics not in {UNROUTED, EXCLUDED}
    ):
        raise ValueError(f'{sid}: source and route selection disagree with catalog')
    if semantics == ALTERNATIVES:
        return tuple((route,) for route in routes)
    if routes:
        return (tuple(dict.fromkeys([*routes, *specific])),)
    return ()


def register_summary(directory, graph, catalog, source=None, emit_all=False):
    snapshot = json.loads((directory / 'snapshot.json').read_bytes())
    register = directory / 'paper_routes.jsonl.gz'
    compressed = hashlib.sha256(register.read_bytes()).hexdigest()
    if compressed != snapshot['register_gzip_sha256']:
        raise ValueError('register gzip digest differs from snapshot')

    @cache
    def register_fields(groups):
        closure = set().union(*(graph.closures[k] for group in groups for k in group))
        kinds = {k: graph.nodes[k]['kind'] for k in closure}
        return {
            'candidate_shared_dependency_ids': sorted(
                k for k in closure if kinds[k] not in {'paper_route', 'paper_assumption'}),
            'candidate_fundamental_dependency_ids': sorted(
                k for k in closure if kinds[k] in {'fundamental_law', 'classical_limit'}),
            'candidate_continuum_balance_dependency_ids': sorted(k for k in closure if kinds[k] == 'continuum_balance'),
            'candidate_paper_assumption_types': sorted(k for k in closure if kinds[k] == 'paper_assumption'),
        }

    @cache
    def branch_reach(groups, kind):
        if not groups:
            return 'no_route'
        hits = [any(graph.nodes[key]['kind'] == kind
                    for names in graph.describe(g)['leaves'].values() for key in names) for g in groups]
        if all(hits):
            return 'all_branches'
        return 'some_branches' if any(hits) else 'no_branch'

    digest = hashlib.sha256()
    seen = set()
    semantics_counts = Counter()
    reach_counts = Counter()
    input_counts = Counter()
    law_by_semantics = {}
    selected = None
    with gzip.open(register, 'rb') as stream:
        for line in stream:
            digest.update(line)
            row = json.loads(line)
            sid = row['source_id']
            if sid in seen:
                raise ValueError(f'duplicate source {sid}')
            seen.add(sid)
            groups = source_roots(row, catalog)
            for field, expected in register_fields(groups).items():
                if row[field] != expected:
                    raise ValueError(f'{sid}: retained {field} differs from graph closure')
            semantics = row['route_selection_semantics']
            reach = branch_reach(groups, 'fundamental_law')
            input_reach = branch_reach(groups, 'paper_assumption')
            input_counts[input_reach] += 1
            semantics_counts[semantics] += 1
            reach_counts[reach] += 1
            law_by_semantics.setdefault(semantics, Counter())[reach] += 1
            if emit_all or sid == source:
                record = {
                    'source_id': sid, 'route_selection_semantics': semantics,
                    'routing_basis': row['routing_basis'], 'source_specific_prerequisites':
                        row['source_checked_partial_specific_dependency_ids'],
                    'branches_reaching_physical_laws': reach,
                    'branches_requiring_source_inputs': input_reach, 'branches': [graph.describe(g) for g in groups],
                    'evidence_scope': 'catalog_obligations_only',
                }
                if emit_all:
                    print(json.dumps(record, sort_keys=True, separators=(',', ':')))
                else:
                    selected = record
    if len(seen) != snapshot['paper_records'] or digest.hexdigest() != snapshot['register_uncompressed_sha256']:
        raise ValueError('source count or uncompressed register digest differs from snapshot')
    if source is not None:
        if selected is None:
            raise ValueError(f'unknown source {source}')
        return selected
    routes = sorted(k for k, n in graph.nodes.items() if n['kind'] == 'paper_route')
    return {
        'format': 'geolean-earth-challenge-physics-trace-summary/1',
        'evidence_scope': 'catalog_obligations_only',
        'paper_records': len(seen), 'catalog_nodes': len(graph.nodes),
        'catalog_terminal_count': len(graph.terminals),
        'catalog_terminals': {kind: sorted(k for k, v in graph.terminals.items() if v == kind)
                              for kind in sorted(set(graph.terminals.values()))},
        'routes_without_a_physical_law_in_catalog_closure':
            [r for r in routes if branch_reach(((r,),), 'fundamental_law') == 'no_branch'],
        'source_counts_by_route_semantics': semantics_counts,
        'source_counts_by_branches_reaching_physical_laws': reach_counts,
        'source_counts_by_branches_requiring_source_inputs': input_counts,
        'source_counts_by_semantics_and_law_reach': law_by_semantics,
        'register_gzip_sha256': compressed,
        'catalog_sha256': hashlib.sha256((directory / 'proof_relationship_catalog.json').read_bytes()).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--catalog-dir', type=Path, default=CATALOG_DIR,
                        help='directory with retained catalog, paper register and snapshot')
    query = parser.add_mutually_exclusive_group()
    query.add_argument('--source', metavar='SOURCE_ID')
    query.add_argument('--node', metavar='CATALOG_ID')
    query.add_argument('--all-sources', action='store_true', help='stream every source trace as JSONL')
    args = parser.parse_args()
    try:
        catalog = json.loads((args.catalog_dir / 'proof_relationship_catalog.json').read_bytes())
        graph = DependencyGraph(catalog)
        result = (graph.trace_node(args.node) if args.node else
                  register_summary(args.catalog_dir, graph, catalog, args.source, args.all_sources))
        if not args.all_sources:
            print(json.dumps(result, indent=2, sort_keys=True))
    except (KeyError, OSError, ValueError) as exc:
        parser.exit(1, f'{parser.prog}: {exc}\n')


if __name__ == '__main__':
    main()
