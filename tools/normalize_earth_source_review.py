#!/usr/bin/env python3
"""Preserve a source review while making its evidence paths corpus-relative."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PureWindowsPath
from tempfile import NamedTemporaryFile


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def corpus_path(corpus: Path, value: str) -> Path:
    """Reject both lexical escapes and symlinks pointing outside the corpus."""
    if (not isinstance(value, str) or not value.strip() or '\\' in value
            or PureWindowsPath(value).drive or Path(value).is_absolute()
            or '..' in Path(value).parts):
        raise ValueError(f'invalid corpus-relative path: {value!r}')
    path = (corpus / value).resolve()
    if not path.is_relative_to(corpus):
        raise ValueError(f'path outside corpus: {value!r}')
    return path


def pages_with_attestation(items: list, review: dict, count_key: str) -> list:
    """Use a recorded inspection roster or exact count for this group only."""
    pages = [{'path': item} if isinstance(item, str) else item for item in items]
    count = review.get(count_key)
    roster = review.get('physical_pages_visually_inspected')
    complete = review.get('original_page_read_complete') is True
    counted = type(count) is int and count == len(pages)
    if len({p['path'] for p in pages}) != len(pages):
        raise ValueError('duplicate page path in source review')
    for index, page in enumerate(pages, 1):
        number = page.get('physical_pdf_page', page.get('physical_page', index))
        if roster is None:
            confirmed = counted
        else:
            confirmed = (isinstance(roster, list) and type(number) is int and
                         any(type(n) is int and n == number for n in roster))
        if complete and confirmed:
            page.setdefault('visually_inspected', True)
    return pages


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--corpus-root', type=Path, required=True)
    parser.add_argument('--review', type=Path, required=True)
    parser.add_argument('--evidence-root', required=True,
                        help='Review evidence directory relative to corpus root')
    parser.add_argument('--output', required=True,
                        help='Normalized review path relative to corpus root')
    parser.add_argument('--manifest', type=Path,
                        help='Optional artifact manifest supplying page hashes')
    parser.add_argument('--next-action',
                        help='Required only when the source review omits next_action')
    args = parser.parse_args()

    corpus = args.corpus_root.resolve(strict=True)
    source = args.review.resolve(strict=True)
    raw = source.read_bytes()
    data = json.loads(raw)
    corpus_path(corpus, args.evidence_root)
    evidence_root = Path(args.evidence_root).as_posix()
    output = corpus_path(corpus, args.output)
    if (corpus / args.output).is_symlink() or output == corpus:
        raise ValueError('output must be a regular corpus file')
    protected = {source}
    rewritten = []
    adaptations = []

    review = data.get('original_page_review', {})
    if 'page_images' not in data and review.get('page_images'):
        data['page_images'] = pages_with_attestation(
            review['page_images'], review, 'original_pages_visually_inspected')
        adaptations.append('Promoted original_page_review.page_images to page_images')
    data['page_images'] = [
        {'path': page} if isinstance(page, str) else page
        for page in data.get('page_images', [])]
    identity = data.get('identity_version_and_hash', {})
    version_identity = data.get('identity_and_version_resolution', {})
    if 'doi_family' not in data and version_identity.get('doi_family'):
        data['doi_family'] = version_identity['doi_family']
        adaptations.append(
            'Promoted identity_and_version_resolution.doi_family to doi_family')
    if 'original_pdf' not in data and identity.get('original_main_pdf'):
        data['original_pdf'] = identity['original_main_pdf']
        adaptations.append(
            'Promoted identity_version_and_hash.original_main_pdf to original_pdf')
    visual_review = data.get('original_page_visual_review', {})
    if not data.get('page_images') and visual_review.get('main_page_images'):
        for component, prefix in (('article', 'main'), ('supplement', 'supplement')):
            pages = pages_with_attestation(
                visual_review.get(prefix + '_page_images', []), visual_review,
                prefix + '_pages_rendered_and_visually_inspected')
            for number, page in enumerate(pages, 1):
                page.setdefault('source_component', component)
                page.setdefault('physical_pdf_page', number)
                data['page_images'].append(page)
        adaptations.append(
            'Structured original_page_visual_review article and supplement page images')
    if ('supporting_source_artifacts' not in data and
            identity.get('publisher_supplement')):
        data['supporting_source_artifacts'] = [identity['publisher_supplement']]
        adaptations.append(
            'Promoted identity_version_and_hash.publisher_supplement to '
            'supporting_source_artifacts')
    if 'units' not in data and 'units_and_symbols' in data:
        data['units'] = data['units_and_symbols']
        adaptations.append('Aliased units_and_symbols to units')
    eligibility = data.get('scientific_workflow_eligibility', {})
    if eligibility.get('decision') == 'ELIGIBLE':
        eligibility['decision'] = 'ELIGIBLE_SOURCE_REVIEWED_WORKFLOW'
        adaptations.append('Expanded bare ELIGIBLE decision to the generator schema')
    if 'next_action' not in data:
        if not args.next_action:
            raise ValueError('source review lacks next_action; supply --next-action')
        data['next_action'] = args.next_action
        adaptations.append('Added explicit next_action without changing scientific scope')

    manifest_by_path = {}
    if args.manifest:
        manifest_path = args.manifest.resolve(strict=True)
        protected.add(manifest_path)
        if manifest_path.suffix == '.json':
            manifest = json.loads(manifest_path.read_bytes())
            artifacts = manifest.get('artifacts', manifest.get('files', []))
        else:
            artifacts = []
            for line in manifest_path.read_text(encoding='utf-8').splitlines():
                sha256, separator, relative_path = line.partition('  ')
                if separator and len(sha256) == 64:
                    artifacts.append({'path': relative_path, 'sha256': sha256})
            adaptations.append('Read page hashes from a text SHA-256 manifest')
        for item in artifacts:
            key = item['path']
            if manifest_by_path.setdefault(key, item['sha256']) != item['sha256']:
                raise ValueError(f'conflicting manifest hashes: {key}')

    def verify(item: dict, *, page: bool = False) -> None:
        value = item['path']
        if page and item.get('visually_inspected') is not True:
            raise ValueError(f'missing visual inspection evidence: {value}')
        if not isinstance(value, str) or not value.strip():
            raise ValueError('empty artifact path')
        if Path(value).is_absolute() or PureWindowsPath(value).drive:
            raise ValueError(f'invalid corpus-relative path: {value!r}')
        relative = Path(value)
        if not value.startswith(('payloads/', 'references/', 'proof_evidence/')):
            relative = Path(evidence_root) / relative
        normalized = relative.as_posix()
        path = corpus_path(corpus, normalized)
        protected.add(path)
        if normalized != value:
            item['path'] = normalized
            rewritten.append({'field': 'path', 'from': value, 'to': normalized})
        if page:
            for key in (value, normalized):
                if key in manifest_by_path:
                    if 'sha256' not in item:
                        item['sha256'] = manifest_by_path[key]
                        adaptations.append(f'Supplied page hash from manifest: {key}')
                    elif item['sha256'] != manifest_by_path[key]:
                        raise ValueError(f'page disagrees with manifest: {key}')
        if not path.is_file() or digest(path) != item.get('sha256'):
            raise ValueError(f'hash mismatch after normalization: {path}')

    if not data['page_images']:
        raise ValueError('source review lacks original pages')
    verify(data['original_pdf'])
    checked = 1
    if data.get('corrigendum_pdf') is not None:
        if not data.get('corrigendum_page_images'):
            raise ValueError('corrigendum lacks reviewed pages')
        verify(data['corrigendum_pdf'])
        checked += 1
    for key in ('page_images', 'supporting_source_artifacts', 'corrigendum_page_images',
                'supplement_page_images'):
        for item in data.get(key, []):
            verify(item, page=key != 'supporting_source_artifacts')
            checked += 1
    if output in protected or (output.exists() and any(output.samefile(p) for p in protected)):
        raise ValueError('output would overwrite source evidence')

    data['path_normalization'] = {
        'format': 'earth-source-review-corpus-relative-paths/1',
        'source_review_path': str(source),
        'source_review_sha256': hashlib.sha256(raw).hexdigest(),
        'evidence_root': evidence_root,
        'rewritten_paths': rewritten,
        'schema_adaptations': adaptations,
        'scientific_content_changed': False,
    }

    # Publish only after the complete review has passed, including any correction.
    payload = json.dumps(data, ensure_ascii=False, indent=2) + '\n'
    output.parent.mkdir(parents=True, exist_ok=True)
    temp = NamedTemporaryFile(dir=output.parent, mode='w', encoding='utf-8', delete=False)
    temporary = Path(temp.name)
    try:
        with temp:
            temp.write(payload)
        temporary.replace(output)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'output': args.output, 'sha256': digest(output),
                      'rewritten_paths': len(rewritten),
                      'schema_adaptations': len(adaptations),
                      'verified_artifacts': checked}, indent=2))


if __name__ == '__main__':
    main()
