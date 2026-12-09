#!/usr/bin/env python3
"""Find conservative cross-DOI paper-family leads and exact PDF versions.

An identical normalized title is a review lead, never a same-paper decision.
An identical original PDF payload, rehashed here, establishes the same
document bytes even when the source records use different DOI-family keys.
The external source register and payload store are read-only.
"""

import argparse
import collections
import hashlib
import json
import unicodedata
from pathlib import Path


ROOT = Path('/Volumes/KINGSTON/earth_challenge_experiments')
OUT = Path(__file__).resolve().parents[1] / 'provenance/earth-challenge'
EXCLUDED_TITLES = {'no title available', 'untitled'}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def title_key(title):
    value = unicodedata.normalize('NFKC', title).casefold()
    value = ''.join(char if unicodedata.category(char)[0] in 'LN' else ' '
                    for char in value)
    value = ' '.join(value.split())
    if len(value.replace(' ', '')) < 15 or value in EXCLUDED_TITLES:
        return None
    return value


def assets_for_source(root, source_id):
    path = root / 'references' / source_id / 'assets.json'
    if not path.is_file():
        return [], None
    raw = path.read_bytes()
    assets = json.loads(raw)
    pdfs = []
    for asset in assets:
        if (asset.get('status') != 'VERIFIED_PORTABLE' or
                not asset.get('original_path', '').lower().endswith('.pdf')):
            continue
        digest = asset.get('sha256')
        if not isinstance(digest, str) or len(digest) != 64:
            raise ValueError(f'{source_id}: malformed original PDF hash')
        expected = f'payloads/sha256/{digest[:2]}/{digest}'
        if asset.get('payload_path') != expected:
            raise ValueError(f'{source_id}: noncanonical original PDF pointer')
        pdfs.append(digest)
    return sorted(set(pdfs)), sha(raw)


def generated(root):
    source_raw = (root / 'geoscience_goal_register.jsonl').read_bytes()
    sources = [json.loads(line) for line in source_raw.splitlines()]
    if len(sources) != 93975 or len({r['source_id'] for r in sources}) != len(sources):
        raise ValueError('source register identity drift')
    by_title = collections.defaultdict(list)
    for source in sources:
        key = title_key(source.get('title') or '')
        if key:
            by_title[key].append(source)
    groups = []
    verified_payload_hashes = set()
    for key, members in sorted(by_title.items()):
        families = {member['doi_family'] for member in members}
        if len(members) < 2 or len(families) < 2:
            continue
        members.sort(key=lambda member: member['source_id'])
        pdf_sources = collections.defaultdict(set)
        asset_manifest_hashes = {}
        for member in members:
            source_id = member['source_id']
            pdf_hashes, manifest_hash = assets_for_source(root, source_id)
            if manifest_hash:
                asset_manifest_hashes[source_id] = manifest_hash
            for pdf_hash in pdf_hashes:
                pdf_sources[pdf_hash].add(source_id)
        exact_pdf_groups = []
        by_id = {member['source_id']: member for member in members}
        for pdf_hash, ids in sorted(pdf_sources.items()):
            if (len(ids) < 2 or
                    len({by_id[source_id]['doi_family'] for source_id in ids}) < 2):
                continue
            payload = root / f'payloads/sha256/{pdf_hash[:2]}/{pdf_hash}'
            if not payload.is_file() or file_sha(payload) != pdf_hash:
                raise ValueError(f'cross-DOI original PDF payload drift: {pdf_hash}')
            verified_payload_hashes.add(pdf_hash)
            exact_pdf_groups.append({
                'original_pdf_sha256': pdf_hash,
                'source_ids': sorted(ids),
                'status': 'IDENTICAL_ORIGINAL_PDF_BYTES_VERIFIED',
                'same_document_version_verified': True,
            })
        fingerprint = sha(key.encode())
        groups.append({
            'title_fingerprint_sha256': fingerprint,
            'source_ids': [member['source_id'] for member in members],
            'doi_family_keys': sorted(families),
            'source_assets_manifest_sha256': dict(sorted(asset_manifest_hashes.items())),
            'verified_identical_pdf_byte_groups': exact_pdf_groups,
            'title_match_status': 'CROSS_DOI_TITLE_COLLISION_REVIEW_REQUIRED',
            'title_match_alone_proves_same_paper_family': False,
        })
    groups.sort(key=lambda group: group['title_fingerprint_sha256'])
    candidate_raw = (json.dumps({
        'format': 'geolean-cross-doi-title-candidates/1',
        'source_register_sha256': sha(source_raw),
        'groups': groups,
    }, ensure_ascii=False, indent=2, sort_keys=True) + '\n').encode()
    summary = {
        'format': 'geolean-cross-doi-title-summary/1',
        'source_register_sha256': sha(source_raw),
        'candidate_index_sha256': sha(candidate_raw),
        'cross_doi_normalized_title_groups': len(groups),
        'records_in_cross_doi_title_groups': sum(len(g['source_ids']) for g in groups),
        'verified_identical_original_pdf_byte_groups': sum(
            len(g['verified_identical_pdf_byte_groups']) for g in groups),
        'records_in_verified_identical_pdf_byte_groups': len({
            source_id for group in groups
            for pdf_group in group['verified_identical_pdf_byte_groups']
            for source_id in pdf_group['source_ids']}),
        'unique_pdf_payloads_rehashed': len(verified_payload_hashes),
        'title_only_groups_remain_unresolved': sum(
            not g['verified_identical_pdf_byte_groups'] for g in groups),
    }
    summary_raw = (json.dumps(summary, indent=2, sort_keys=True) + '\n').encode()
    return candidate_raw, summary_raw, summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--corpus-root', type=Path, default=ROOT)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    index_raw, summary_raw, summary = generated(args.corpus_root)
    outputs = {
        OUT / 'cross_doi_title_candidates.json': index_raw,
        OUT / 'cross_doi_title_candidate_summary.json': summary_raw,
    }
    for path, content in outputs.items():
        if args.check:
            if not path.is_file() or path.read_bytes() != content:
                raise ValueError(f'cross-DOI title candidate drift: {path}')
        else:
            temporary = path.with_name(path.name + '.tmp')
            temporary.write_bytes(content)
            temporary.replace(path)
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
