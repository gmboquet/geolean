"""Regression coverage for branch semantics, unresolved premises and source selection."""

import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import pytest


TOOL = Path(__file__).resolve().parents[1] / 'tools/trace_earth_challenge_physics.py'


def run(directory, *query, success=True):
    result = subprocess.run([sys.executable, str(TOOL), '--catalog-dir', str(directory), *query],
                            capture_output=True, text=True)
    if success:
        assert result.returncode == 0, result.stderr
        return json.loads(result.stdout)
    assert result.returncode != 0
    return result.stderr


def write_register(path, rows):
    raw = b''.join((json.dumps(row) + '\n').encode() for row in rows)
    packed = gzip.compress(raw, mtime=0)
    (path / 'paper_routes.jsonl.gz').write_bytes(packed)
    (path / 'snapshot.json').write_text(json.dumps({
        'paper_records': len(rows),
        'register_gzip_sha256': hashlib.sha256(packed).hexdigest(),
        'register_uncompressed_sha256': hashlib.sha256(raw).hexdigest(),
    }))


@pytest.fixture
def register(tmp_path):
    def node(kind, status, *requires):
        return {'kind': kind, 'formalization_status': status, 'requires': list(requires)}

    catalog = {
        'nodes': {
            'LAW': node('fundamental_law', 'STARTING_PHYSICS_LAW_ASSUMED'),
            'SITE': node('paper_assumption', 'SOURCE_BINDING_REQUIRED'),
            'MATH': node('numerical_method', 'UNIMPLEMENTED'),
            'ROUTE_A': node('paper_route', 'SOURCE_ROUTE_REVIEW_REQUIRED', 'LAW'),
            'ROUTE_B': node('paper_route', 'SOURCE_ROUTE_REVIEW_REQUIRED', 'MATH'),
        },
        'source_checked_partial_route_overrides': {'joint': ['ROUTE_A', 'ROUTE_B']},
        'source_checked_partial_specific_dependency_overrides': {'joint': ['SITE']},
        'source_reviewed_eligible_workflow_routes': {}, 'source_reviewed_workflow_exclusions': {},
    }
    (tmp_path / 'proof_relationship_catalog.json').write_text(json.dumps(catalog))
    candidate = {
        'source_id': 'alternatives', 'routing_basis': 'TOPIC_LABEL_CANDIDATE_ONLY',
        'route_selection_semantics': 'ALTERNATIVES_REQUIRE_SOURCE_SELECTION',
        'route_ids': ['ROUTE_A', 'ROUTE_B'], 'source_checked_partial_specific_dependency_ids': [],
        'candidate_shared_dependency_ids': ['LAW', 'MATH'], 'candidate_fundamental_dependency_ids': ['LAW'],
        'candidate_continuum_balance_dependency_ids': [], 'candidate_paper_assumption_types': [],
    }
    joint = dict(candidate, source_id='joint', routing_basis='SOURCE_CHECKED_PARTIAL_THEORY',
                 route_selection_semantics='JOINT_PARTIAL_SOURCE_ROUTE',
                 source_checked_partial_specific_dependency_ids=['SITE'], candidate_paper_assumption_types=['SITE'])
    unknown = dict(candidate, source_id='unrouted', routing_basis='UNROUTED_SOURCE_REVIEW_REQUIRED',
                   route_selection_semantics='NO_ROUTE_SELECTED',
                   route_ids=[], candidate_shared_dependency_ids=[], candidate_fundamental_dependency_ids=[])
    write_register(tmp_path, [candidate, joint, unknown])
    return tmp_path, [candidate, joint, unknown]


def test_keeps_alternatives_and_input_free_math_separate(register):
    path, _ = register
    row = run(path, '--source', 'alternatives')
    law, math = row['branches']
    assert row['branches_reaching_physical_laws'] == 'some_branches'
    assert law['leaves'] == {'assumed_physical_laws': ['LAW']}
    assert math['leaves'] == {'mathematical_or_method_leaves': ['MATH']}
    assert math['unimplemented_nodes'] == ['MATH']
    assert row['evidence_scope'] == 'catalog_obligations_only'
    assert run(path, '--node', 'ROUTE_B')['one_path_to_each_leaf'] == {'MATH': ['ROUTE_B', 'MATH']}


def test_combines_reviewed_routes_and_specific_input(register):
    path, _ = register
    row = run(path, '--source', 'joint')
    branch, = row['branches']
    assert branch['roots'] == ['ROUTE_A', 'ROUTE_B', 'SITE']
    assert branch['leaves']['source_inputs'] == ['SITE']
    report = run(path)
    assert report['source_counts_by_branches_reaching_physical_laws'] == {
        'all_branches': 1, 'some_branches': 1, 'no_route': 1}
    assert report['source_counts_by_branches_requiring_source_inputs'] == {
        'all_branches': 1, 'no_branch': 1, 'no_route': 1}


def test_unselected_routes_and_unknown_identifiers(register):
    path, _ = register
    assert run(path, '--source', 'unrouted')['branches'] == []
    assert 'unknown source' in run(path, '--source', 'missing', success=False)
    assert 'unknown catalog node' in run(path, '--node', 'missing', success=False)


@pytest.mark.parametrize('tamper', ['remove_override', 'misreport_closure', 'edit_digest'])
def test_rejects_inconsistent_inputs(register, tamper):
    path, rows = register
    if tamper == 'remove_override':
        rows[1]['source_checked_partial_specific_dependency_ids'] = []
    elif tamper == 'misreport_closure':
        rows[0]['candidate_fundamental_dependency_ids'] = []
    write_register(path, rows)
    if tamper == 'edit_digest':
        with (path / 'paper_routes.jsonl.gz').open('ab') as stream:
            stream.write(b'\0')
    run(path, success=False)
