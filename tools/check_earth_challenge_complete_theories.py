"""Check pinned source reviews against the contents of the aggregate Lean build.

A review determines the paper's scientific claims and their correspondence to
Lean statements. The machine checks verify the paper version, evidence custody,
exact graph cover, actual theorem types and reuse, and the standard axiom set.
"""

import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from physical_basis import PHYSICAL_SCOPES, basis_checks

AUDIT_PREFIX = 'earth-theorem-audit '
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
LEAN_NAME = re.compile(r'GeoLean(?:\.[A-Za-z_][A-Za-z_0-9\x27]*)+\Z')
PROJECT_IMPORT = re.compile(r'^import\s+(GeoLean\.[A-Za-z_0-9.\x27]+)', re.MULTILINE)
SHA256 = re.compile(r'[a-f0-9]{64}\Z')
SCOPE_FIELDS = {
    'domain', 'composition', 'units', 'equations', 'constitutive_laws',
    'initial_and_boundary_conditions', 'coupling', 'approximation_regime',
    'numerical_method',
}


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def check(condition, subject, reason):
    if not condition:
        raise ValueError(f'{subject}: {reason}')


def read_evidence(root, path, expected_sha, subject):
    relative = Path(path)
    check(not relative.is_absolute() and '..' not in relative.parts, subject,
          f'invalid corpus evidence path {path}')
    resolved = (root / relative).resolve()
    check(resolved.is_relative_to(root.resolve()), subject, f'evidence escapes corpus: {path}')
    raw = resolved.read_bytes()
    check(sha256(raw) == expected_sha, subject, f'evidence digest drift: {path}')
    return raw


def nonblank(value):
    return isinstance(value, str) and bool(value.strip())


def proof_reference(item, subject):
    name = item.get('theorem', '')
    check(isinstance(name, str) and LEAN_NAME.fullmatch(name), subject,
          f'invalid GeoLean theorem name: {name}')
    fingerprint = item.get('statement_sha256')
    check(isinstance(fingerprint, str) and SHA256.fullmatch(fingerprint), subject,
          f'missing reviewed Lean statement hash for {name}')
    return name


def reviewed_plan(corpus_root, binding, source, closure, nodes):
    source_id = source['source_id']
    raw = read_evidence(corpus_root, binding['path'], binding['sha256'], source_id)
    review = json.loads(raw)
    check(review['format'] == 'earth-source-complete-lean-theory-review/1', source_id,
          'unexpected completion review format')
    check(review['source_id'] == source_id and review['doi_family'] == source['doi_family'] and
          nonblank(source['doi_family']) and
          review['original_pdf_sha256'] == source['original_pdf_sha256'], source_id,
          'completion review does not match the registered family and original PDF')
    check(source['scientific_workflow_review_status'] == 'ELIGIBLE_SOURCE_CHECKED_WORKFLOW' and
          source['route_ids'], source_id, 'completion requires an eligible original-page route')
    read_evidence(corpus_root, source['original_pdf_path_in_external_corpus'],
                  source['original_pdf_sha256'], source_id)
    check(review['workflow_evidence_sha256'] in {
        source['source_theory_receipt_sha256'], source['source_reviewed_workflow_sha256']
    } - {None}, source_id, 'completion review is stale against original workflow evidence')
    check(review['open_issues'] == [] and
          review['full_scicert_certificate_issued'] is False, source_id,
          'open theory obligations or an out-of-scope SciCert assertion')
    check(nonblank(review['paper_version']) and nonblank(review['family_resolution']) and
          nonblank(review['canonical_family']), source_id,
          'missing paper version or family reconciliation')

    pages = {}
    for page in review['reviewed_pages']:
        number = page['physical_pdf_page']
        check(type(number) is int and number >= 1 and number not in pages and
              page['visually_inspected'] is True, source_id, 'invalid reviewed PDF page')
        read_evidence(corpus_root, page['path'], page['sha256'], source_id)
        pages[number] = page
    check(pages, source_id, 'completion review has no original pages')

    def check_anchor(item):
        check(item['page'] in pages and nonblank(item.get('locator')) and
              nonblank(item.get('interpretation')), source_id,
              'source correspondence lacks a reviewed page, locator or interpretation')

    scope = review['model_scope']
    check(set(scope) == SCOPE_FIELDS, source_id,
          f'incomplete model scope: {sorted(SCOPE_FIELDS ^ set(scope))}')
    for entry in scope.values():
        check_anchor(entry)

    root = review['paper_theorem']
    root_name = proof_reference(root, source_id)
    check_anchor(root)
    claims = review['claims']
    check(isinstance(claims, dict) and claims and all(nonblank(key) for key in claims),
          source_id, 'missing original-page inventory of mathematical claims')
    references = set()
    for claim in claims.values():
        check_anchor(claim)
        references.add(proof_reference(claim, source_id))

    assumptions = review['binders']
    for assumption in assumptions:
        check_anchor(assumption)
        check(nonblank(assumption.get('name')) and nonblank(assumption.get('type')), source_id,
              'untyped paper theorem binder')

    covered = review['dependency_discharges']
    check(set(covered) == closure, source_id,
          f'completion cover differs from the source route: {sorted(set(covered) ^ closure)}')
    for name, item in covered.items():
        check_anchor(item)
        node = nodes[name]
        method = item['kind']
        if node['kind'] == 'paper_route':
            check(method == 'paper_theorem', source_id, f'route {name} lacks a paper theorem')
        elif method == 'source_hypothesis':
            scope = review.get('physical_scope')
            explicit_root = isinstance(scope, str) and scope in PHYSICAL_SCOPES and (
                name == PHYSICAL_SCOPES[scope][-1] and node['kind'] == 'fundamental_law')
            binder_index = item['binder_index']
            check(node['kind'] == 'paper_assumption' or
                  node['formalization_status'] == 'STARTING_PHYSICS_LAW_ASSUMED' or explicit_root, source_id,
                  f'{name} cannot be discharged by a paper hypothesis')
            check(type(binder_index) is int and 0 <= binder_index < len(assumptions),
                  source_id, f'{name} does not bind a theorem parameter')
            if node['kind'] == 'fundamental_law':
                check(assumptions[binder_index].get('proposition') is True, source_id,
                      f'{name} requires a named law premise')
        elif method == 'lean_theorem':
            theorem = proof_reference(item, source_id)
            check(theorem != root_name, source_id, f'{name} requires its own proof dependency')
            references.add(theorem)
        else:
            raise ValueError(f'{source_id}: unknown discharge kind for {name}: {method}')
    # The final statement may itself express one source claim.
    references.discard(root_name)
    return review, references


def lean_reports(repo, requests, physical_checks=()):
    driver = [
        'import GeoLean',
        'import GeoLean.Proof.EarthChallengeTheoremAudit',
        '',
    ]
    driver.extend(physical_checks)
    for theorem, references in requests.items():
        check(all(LEAN_NAME.fullmatch(name) for name in {theorem} | references),
              'Earth Challenge theorem audit', 'invalid Lean identifier in audit request')
        driver.append(f'#earth_theorem_audit {theorem} uses [{", ".join(sorted(references))}]')
    with tempfile.TemporaryDirectory(prefix='geolean-earth-theory-') as tmp:
        path = Path(tmp) / 'EarthChallengeCompletionAudit.lean'
        path.write_text('\n'.join(driver) + '\n')
        build = subprocess.run(
            ['lake', 'build', 'GeoLean.Proof.EarthChallengeTheoremAudit', 'GeoLean'],
            cwd=repo, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        check(build.returncode == 0, 'Earth Challenge aggregate', build.stdout[-8000:])
        bad_reports = [
            match.group(0) for match in re.finditer(r'depends on axioms: \[([^\]]+)\]', build.stdout)
            if set(a.strip() for a in match.group(1).split(',')) - STANDARD_AXIOMS
        ]
        check(not bad_reports and 'declaration uses \x27sorry\x27' not in build.stdout,
              'Earth Challenge aggregate', f'nonstandard axioms or unfinished proof: {bad_reports}')
        output = subprocess.run(['lake', 'env', 'lean', '-t', '0', '--json', str(path)], cwd=repo,
                                capture_output=True, text=True)
        check(output.returncode == 0, 'Earth Challenge theorem audit',
              output.stdout + output.stderr)
    reports = {}
    for line in output.stdout.splitlines():
        message = json.loads(line)
        data = message['data']
        if message['severity'] != 'information' or not data.startswith(AUDIT_PREFIX):
            raise ValueError(f'unexpected Lean message: {data}')
        report = json.loads(data.removeprefix(AUDIT_PREFIX))
        theorem = report['theorem']
        check(theorem not in reports, theorem, 'duplicate live audit report')
        check(not set(report['axioms']) - STANDARD_AXIOMS, theorem,
              f'nonstandard axioms: {report["axioms"]}')
        check(set(report['checked_uses']) == requests.get(theorem), theorem,
              'proof reuse audit differs from the reviewed dependency list')
        reports[theorem] = report
    check(set(reports) == set(requests), 'Earth Challenge theorem audit', 'missing live reports')
    return reports


def module_source_hashes(repo, modules, cache):
    """Bind definitions imported by the reviewed theorem statements."""
    pending = list(modules)
    result = {}
    while pending:
        module = pending.pop()
        if module in result:
            continue
        check(LEAN_NAME.fullmatch(module), 'Earth Challenge theorem audit',
              f'invalid project module {module}')
        if module not in cache:
            raw = (repo / 'lean' / Path(*module.split('.')).with_suffix('.lean')).read_bytes()
            cache[module] = sha256(raw), PROJECT_IMPORT.findall(raw.decode())
        result[module], imports = cache[module]
        pending.extend(imports)
    return result


def verified_completions(repo, corpus_root, candidates, nodes):
    if not candidates:
        return {}
    requests = {}
    physical_checks = []
    plans = []
    for source, binding, closure in candidates:
        review, references = reviewed_plan(corpus_root, binding, source, closure, nodes)
        root = review['paper_theorem']
        statements, certificate = basis_checks(review, nodes)
        physical_checks.extend(statements)
        if certificate:
            requests.setdefault(certificate, set())
        requests.setdefault(root['theorem'], set()).update(references)
        for theorem in references:
            requests.setdefault(theorem, set())
        plans.append((review, binding, references, certificate))
    before_build = {}
    for review, _, _, _ in plans:
        modules = review['lean_module_sha256']
        actual = module_source_hashes(repo, modules, before_build)
        check(actual == modules, review['source_id'],
              'reviewed module digest or import inventory drift')
    reports = lean_reports(repo, requests, physical_checks)

    completed = {}
    family_keys = {}
    version_keys = {}
    after_build = {}
    for review, binding, references, certificate in plans:
        source_id = review['source_id']
        canonical = review['canonical_family']
        check(family_keys.setdefault(review['doi_family'], canonical) == canonical and
              version_keys.setdefault(review['original_pdf_sha256'], canonical) == canonical,
              source_id, 'equivalent sources have different canonical completion families')

        def check_statement(item):
            report = reports[item['theorem']]
            check(sha256(report['statement'].encode()) == item['statement_sha256'],
                  source_id, f'Lean statement drift: {item["theorem"]}')
            return report

        root = check_statement(review['paper_theorem'])
        live_modules = {root['module']} | {reports[name]['module'] for name in references}
        if certificate:
            live_modules.add(reports[certificate]['module'])
        actual = module_source_hashes(repo, live_modules, after_build)
        check(actual == review['lean_module_sha256'], source_id,
              'live proof modules differ from the reviewed import inventory')
        reviewed_binders = [
            {key: binder[key] for key in ('name', 'type', 'proposition')}
            for binder in review['binders']
        ]
        check(root['binders'] == reviewed_binders, source_id, 'paper theorem binder drift')
        for claim in review['claims'].values():
            check_statement(claim)
        for name, item in review['dependency_discharges'].items():
            if item['kind'] == 'lean_theorem':
                report = check_statement(item)
                modules = nodes[name]['lean_modules']
                check(not modules or report['module'] in modules, source_id,
                      f'proof for {name} does not come from a registered shared module')
        completed[source_id] = {
            'paper_theorem': root['theorem'],
            'paper_version': review['paper_version'],
            'canonical_family': canonical,
            'review_path_in_external_corpus': binding['path'],
            'review_sha256': binding['sha256'],
            'theorem_statement_sha256': review['paper_theorem']['statement_sha256'],
            'standard_axioms': sorted(root['axioms']),
            'checked_dependency_ids': sorted(review['dependency_discharges']),
            'checked_claim_ids': sorted(review['claims']),
        }
        if certificate:
            completed[source_id]['physical_basis'] = {
                'scope': review['physical_scope'], 'certificate': certificate,
            }
    return completed
