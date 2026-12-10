#!/usr/bin/env python3
"""Index mathematical claim leads without reproducing source-paper prose.

This is a candidate queue, not a transcription, Lean proof, or SciCert result.
The PDF rights audit is retained for downstream asset reuse, but it does not
filter identification of mathematical formulas, methods, and source anchors.
"""

import argparse
import collections
import gzip
import hashlib
import io
import json
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = Path('/Volumes/KINGSTON/earth_challenge_experiments')
OUTPUT = REPO / 'provenance/earth-challenge/math_claim_intake.jsonl.gz'
SUMMARY = REPO / 'provenance/earth-challenge/math_claim_intake_summary.json'
ROUTE_KEYS = ('source_id', 'doi_family')


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def rows(path, compressed=False):
    raw = path.read_bytes()
    content = gzip.decompress(raw) if compressed else raw
    return [json.loads(line) for line in content.splitlines()], sha(raw)


def by_id(items, label):
    result = {item['source_id']: item for item in items}
    if len(result) != len(items):
        raise ValueError(f'duplicate {label} source ID')
    return result


def build(corpus):
    routes, _ = rows(REPO / 'provenance/earth-challenge/paper_routes.jsonl.gz', True)
    recovery, recovery_sha = rows(corpus / 'openalex_geoscience_pdf_recovery.jsonl')
    provenance, provenance_sha = rows(corpus / 'openalex_geoscience_pdf_provenance.jsonl')
    equations, equation_sha = rows(corpus / 'openalex_geoscience_equation_leads.jsonl')
    route_by_id = by_id(routes, 'route')
    recovery_by_id = by_id(recovery, 'recovery')
    provenance_by_id = by_id(provenance, 'provenance')
    equation_by_id = by_id(equations, 'equation lead')
    records = []
    rights = collections.Counter()
    anchor_count = 0
    route_projection = []
    missing_original_pdfs = []
    verified_fulltext_receipts = 0
    for source_id, receipt in sorted(recovery_by_id.items()):
        if not receipt.get('paper_fulltext_verified'):
            continue
        verified_fulltext_receipts += 1
        if not (corpus / receipt['paper_pdf_path']).is_file():
            missing_original_pdfs.append(source_id)
            continue
        route = route_by_id.get(source_id)
        audit = provenance_by_id.get(source_id)
        lead = equation_by_id.get(source_id)
        if not route or not audit or not lead:
            raise ValueError(f'{source_id}: verified PDF lacks route, rights audit, or equation index')
        route_projection.append({key: route[key] for key in ROUTE_KEYS})
        pdf_hash = receipt['paper_pdf_sha256']
        if ((route['original_pdf_sha256'] is not None and
             route['original_pdf_sha256'] != pdf_hash) or
                lead['paper_pdf_sha256'] != pdf_hash or
                lead['source_id'] != source_id):
            raise ValueError(f'{source_id}: original PDF version mismatch')
        anchors = []
        for item in lead['equation_text_leads']:
            page, line = item['physical_pdf_page'], item['physical_page_line']
            if type(page) is not int or page < 1 or type(line) is not int or line < 1:
                raise ValueError(f'{source_id}: invalid physical page/line anchor')
            anchors.append({
                'physical_pdf_page': page,
                'physical_page_line': line,
                'equation_label_candidate': item.get('extracted_equation_label'),
                'lead_kind': item['lead_kind'],
                'status': 'UNVERIFIED_TEXT_LEAD_REQUIRES_ORIGINAL_PAGE_REVIEW',
            })
        anchor_count += len(anchors)
        rights[audit['rights_status']] += 1
        completion = route.get('complete_theory_evidence')
        complete = route['complete_fundamental_to_paper_lean_proof_verified']
        if complete != bool(completion):
            raise ValueError(f'{source_id}: inconsistent proof completion in source register')
        records.append({
            'format': 'geolean-earth-challenge-math-claim-intake/1',
            'source_id': source_id,
            'doi_family': route['doi_family'],
            'original_pdf_sha256': pdf_hash,
            'original_pdf_path_in_external_corpus': receipt['paper_pdf_path'],
            'rights_audit_status_for_asset_reuse': audit['rights_status'],
            'mathematical_claim_intake_status': 'NOT_GATED_BY_PDF_ASSET_REUSE_RIGHTS',
            'candidate_equation_anchors': anchors,
            'paper_claim_source_checked': complete,
            'complete_paper_theory_proof_verified': complete,
            **({'complete_theory_review_sha256': completion['review_sha256']} if complete else {}),
            'full_scicert_certificate_issued': False,
        })
    data = ''.join(json.dumps(r, ensure_ascii=False, sort_keys=True,
                              separators=(',', ':')) + '\n' for r in records).encode()
    buffer = io.BytesIO()
    with gzip.GzipFile(filename='', mode='wb', fileobj=buffer, mtime=0) as out:
        out.write(data)
    compressed = buffer.getvalue()
    summary = {
        'format': 'geolean-earth-challenge-math-claim-intake-summary/1',
        'verified_fulltext_receipts': verified_fulltext_receipts,
        'intact_original_pdf_sources_indexed': len(records),
        'missing_original_pdf_payload_source_ids': missing_original_pdfs,
        'candidate_equation_anchors_unverified': anchor_count,
        'rights_audit_status_for_asset_reuse_counts': dict(sorted(rights.items())),
        'source_route_math_projection_sha256': sha(json.dumps(
            route_projection, ensure_ascii=False, sort_keys=True,
            separators=(',', ':')).encode()),
        'source_recovery_sha256': recovery_sha,
        'source_rights_audit_sha256': provenance_sha,
        'source_equation_leads_sha256': equation_sha,
        'index_gzip_sha256': sha(compressed),
        'source_prose_or_figure_bytes_reproduced': False,
        'complete_paper_theory_proofs_verified': sum(
            r['complete_paper_theory_proof_verified'] for r in records),
        'full_scicert_certificates_issued': 0,
    }
    return compressed, (json.dumps(summary, indent=2, sort_keys=True) + '\n').encode(), summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--corpus-root', type=Path, default=DEFAULT_CORPUS)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    compressed, summary_raw, summary = build(args.corpus_root)
    if args.check:
        if OUTPUT.read_bytes() != compressed or SUMMARY.read_bytes() != summary_raw:
            raise ValueError('math claim intake output drift')
    else:
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT.write_bytes(compressed)
        SUMMARY.write_bytes(summary_raw)
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
