#!/usr/bin/env python3
"""Index page-anchored, unverified proof-dependency text leads outside Git.

This is a retrieval aid. A lexical hit never selects a paper's physical law,
establishes a scientific workflow, or discharges a GeoLean premise.
"""

import argparse
import collections
import gzip
import hashlib
import io
import json
import re
from pathlib import Path


DEFAULT_CORPUS = Path('/Volumes/KINGSTON/earth_challenge_experiments')
REPO = Path(__file__).resolve().parents[1]
PDF_STATUS = 'TITLE_AND_PDF_STRUCTURE_VERIFIED'
TEXT_STATUS = {'SEARCHABLE_TEXT', 'SEARCHABLE_TEXT_WITH_SPARSE_PAGES_FLAGGED',
               'PARTIAL_TEXT_VISUAL_OR_OCR_REVIEW'}

# Codes are retrieval terms, not proofs of the named dependency. All matches
# require inspection of the original page, including signs and units.
PATTERNS = {
    'BALANCE_CLASSICAL_MASS': {
        'mass_conservation': r'\b(?:mass conservation|conservation of mass)\b',
        'continuity_equation': r'\bcontinuity equation\b',
    },
    'BALANCE_LINEAR_MOMENTUM': {
        'momentum_equation': r'\b(?:momentum equation|conservation of momentum|momentum balance)\b',
        'cauchy_stress': r'\b(?:Cauchy stress|stress tensor)\b',
    },
    'BALANCE_ENERGY_ENTROPY': {
        'energy_balance': r'\b(?:energy balance|conservation of energy|heat equation)\b',
        'entropy_production': r'\bentropy production\b',
    },
    'BALANCE_CHARGE': {
        'charge_continuity': r'\b(?:charge conservation|charge continuity|current continuity)\b',
    },
    'BALANCE_CHEMICAL_SPECIES': {
        'species_balance': r'\b(?:species balance|species conservation|reactive transport)\b',
    },
    'APPROX_ELASTIC_WAVES': {
        'elastic_wave': r'\b(?:elastic wave|elastodynamic|seismic wave equation)\b',
    },
    'APPROX_FLUID_HYDROSTATIC': {
        'hydrostatic': r'\b(?:hydrostatic approximation|hydrostatic balance|hydrostatic pressure)\b',
    },
    'APPROX_POROUS_FLOW': {
        'darcy': r"\bDarcy(?:'s)? law\b",
        'porous_flow': r'\b(?:porous media flow|groundwater flow equation)\b',
    },
    'APPROX_SHALLOW_ICE_SHELF': {
        'shallow_shelf': r'\b(?:shallow shelf approximation|shallow ice approximation|ice sheet model)\b',
    },
    'APPROX_RADIATIVE_TRANSFER': {
        'radiative_transfer': r'\b(?:radiative transfer equation|radiative transport equation)\b',
    },
    'APPROX_QUASISTATIC_EM': {
        'quasistatic_em': r'\b(?:quasi[- ]static electromagnetic|magnetotelluric|electromagnetic induction)\b',
    },
    'APPROX_REACTIVE_TRANSPORT': {
        'reaction_transport': r'\b(?:reaction[- ]transport|reaction diffusion|reaction kinetics)\b',
    },
    'APPROX_SEDIMENT_TRANSPORT': {
        'sediment_transport': r'\b(?:sediment transport equation|Exner equation|bedload transport)\b',
    },
    'METHOD_FINITE_VOLUME': {
        'finite_volume': r'\bfinite[- ]volume (?:method|scheme|model|discretization)\b',
    },
    'METHOD_FINITE_ELEMENT': {
        'finite_element': r'\bfinite[- ]element (?:method|scheme|model|discretization)\b',
    },
    'METHOD_TIME_EVOLUTION': {
        'time_step': r'\b(?:time[- ]stepping|time integration|time discretization)\b',
    },
    'METHOD_UNCERTAINTY_OBSERVATION': {
        'uncertainty': r'\b(?:uncertainty quantification|Bayesian inference|inverse problem)\b',
    },
}

COMPILED = {node: {code: re.compile(regex, re.IGNORECASE)
                   for code, regex in patterns.items()}
            for node, patterns in PATTERNS.items()}
METHOD_HEADING = re.compile(
    r'^\s*(?:\d+(?:\.\d+)*[.)]?\s*)?(?:materials? and methods?|methods?|' +
    r'methodology|numerical methods?|model formulation|mathematical model)\s*$',
    re.IGNORECASE | re.MULTILINE)
REFERENCES_HEADING = re.compile(r'^\s*(?:references|bibliography)\s*$',
                                re.IGNORECASE | re.MULTILINE)


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def exact_payload_path(root, relative, digest, text=False):
    extension = '.txt' if text else ''
    base = 'recovery/openalex_fulltext/sha256' if text else 'payloads/sha256'
    expected = f'{base}/{digest[:2]}/{digest}{extension}'
    if relative != expected:
        raise ValueError(f'noncanonical payload path: {relative}')
    path = root / relative
    if not path.is_file():
        raise ValueError(f'missing payload: {relative}')
    return path


def index_one(root, source):
    source_id = source['source_id']
    pdf_sha = source['paper_pdf_sha256']
    pdf_path = source['paper_pdf_path']
    exact_payload_path(root, pdf_path, pdf_sha)
    text_path = source['page_preserving_text_payload_path']
    text_sha = Path(text_path).stem
    raw = exact_payload_path(root, text_path, text_sha, text=True).read_bytes()
    if sha256(raw) != text_sha:
        raise ValueError(f'{source_id}: page-preserving text hash drift')
    pages = raw.decode('utf-8', errors='replace').split('\f')
    if pages and not pages[-1].strip():
        pages.pop()
    leads = collections.defaultdict(list)
    method_pages = []
    references_page = None
    for page_number, content in enumerate(pages, 1):
        if (page_number > max(2, len(pages) // 2) and
                REFERENCES_HEADING.search(content)):
            references_page = page_number
            break
        if METHOD_HEADING.search(content):
            method_pages.append(page_number)
        page_hash = sha256(content.encode('utf-8'))
        for node_id, patterns in COMPILED.items():
            if len(leads[node_id]) >= 3:
                continue
            for code, pattern in patterns.items():
                match = pattern.search(content)
                if match:
                    leads[node_id].append({
                        'physical_pdf_page': page_number,
                        'page_text_sha256': page_hash,
                        'character_offset': match.start(),
                        'term_code': code,
                    })
                    break
    return {
        'source_id': source_id,
        'doi_family': source.get('doi_family'),
        'paper_pdf_path': pdf_path,
        'paper_pdf_sha256': pdf_sha,
        'page_preserving_text_path': text_path,
        'page_preserving_text_sha256': text_sha,
        'text_extraction_status': source['page_preserving_text_extraction_status'],
        'paper_pdf_rights_audit_status': source.get('paper_pdf_rights_audit_status'),
        'physical_pdf_pages_in_text': len(pages),
        'references_heading_physical_page': references_page,
        'method_heading_physical_pages': method_pages[:8],
        'candidate_dependency_text_leads': {key: value for key, value in sorted(leads.items())
                                            if value},
        'classification': 'UNVERIFIED_TEXT_LEADS_ONLY',
        'next_action': 'VISUALLY_CHECK_ORIGINAL_PAGES_AND_EXTRACT_EXACT_THEORY',
    }


def generated(root):
    catalog = json.loads((REPO / 'provenance/earth-challenge/proof_relationship_catalog.json').read_bytes())
    missing = set(PATTERNS) - set(catalog['nodes'])
    if missing:
        raise ValueError(f'unknown GeoLean dependency terms: {sorted(missing)}')
    register_path = root / 'geoscience_goal_register.jsonl'
    register_raw = register_path.read_bytes()
    integrity_path = root / 'openalex_geoscience_pdf_payload_integrity_summary.json'
    integrity_raw = integrity_path.read_bytes()
    integrity = json.loads(integrity_raw)
    if integrity['payload_sha256_and_pdf_header_passed'] != 13461:
        raise ValueError('verified PDF payload baseline changed')
    records = []
    matches = collections.Counter()
    extraction = collections.Counter()
    method_count = 0
    for line in register_raw.splitlines():
        source = json.loads(line)
        if source.get('new_openalex_pdf_recovery_status') != PDF_STATUS:
            continue
        if source.get('page_preserving_text_extraction_status') not in TEXT_STATUS:
            raise ValueError(f"{source['source_id']}: missing page-preserving text")
        item = index_one(root, source)
        records.append(item)
        extraction[item['text_extraction_status']] += 1
        method_count += bool(item['method_heading_physical_pages'])
        for node_id in item['candidate_dependency_text_leads']:
            matches[node_id] += 1
    records.sort(key=lambda item: item['source_id'])
    if len(records) != 13461 or len({r['source_id'] for r in records}) != len(records):
        raise ValueError('verified-text source count or IDs changed')
    raw = b''.join((json.dumps(item, ensure_ascii=False, sort_keys=True,
                               separators=(',', ':')) + '\n').encode()
                   for item in records)
    buffer = io.BytesIO()
    with gzip.GzipFile(filename='', mode='wb', fileobj=buffer, mtime=0) as stream:
        stream.write(raw)
    compressed = buffer.getvalue()
    summary = {
        'format': 'earth-source-proof-text-leads/1',
        'scope': 'Lexical page leads only; no original-page visual check, eligibility decision, proof discharge or training rights qualification.',
        'source_register_sha256': sha256(register_raw),
        'pdf_payload_integrity_summary_sha256': sha256(integrity_raw),
        'verified_text_sources_indexed': len(records),
        'sources_with_method_heading_lead': method_count,
        'text_extraction_status_counts': dict(sorted(extraction.items())),
        'sources_with_candidate_lead_by_node': dict(sorted(matches.items())),
        'index_uncompressed_sha256': sha256(raw),
        'index_gzip_sha256': sha256(compressed),
    }
    return compressed, (json.dumps(summary, ensure_ascii=False, sort_keys=True,
                                   indent=2) + '\n').encode(), summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--corpus-root', type=Path, default=DEFAULT_CORPUS)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    compressed, summary_bytes, summary = generated(args.corpus_root)
    outputs = {
        args.corpus_root / 'source_proof_text_leads.jsonl.gz': compressed,
        args.corpus_root / 'source_proof_text_leads_summary.json': summary_bytes,
    }
    for path, content in outputs.items():
        if args.check:
            if not path.is_file() or path.read_bytes() != content:
                raise ValueError(f'source proof lead artifact drift: {path}')
        else:
            temporary = path.with_name(path.name + '.tmp')
            temporary.write_bytes(content)
            temporary.replace(path)
    print(json.dumps({key: summary[key] for key in
                      ('verified_text_sources_indexed',
                       'sources_with_method_heading_lead')}, sort_keys=True))


if __name__ == '__main__':
    main()
