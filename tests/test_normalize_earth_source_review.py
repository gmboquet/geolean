"""Regression tests for Earth Challenge review normalization and custody."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import pytest


TOOL = Path(__file__).resolve().parents[1] / 'tools/normalize_earth_source_review.py'


def evidence(root, name, **fields):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(name.encode())
    return dict(path=name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(), **fields)


@pytest.fixture
def review(tmp_path):
    root = tmp_path / 'corpus' / 'evidence'
    return dict(original_pdf=evidence(root, 'article.pdf'),
                page_images=[evidence(root, 'page.png', visually_inspected=True)],
                next_action='Review equations')


def run(tmp_path, review, *extra, success=True):
    source = tmp_path / 'review.json'
    source.write_text(json.dumps(review))
    cmd = [sys.executable, '-B', str(TOOL), '--corpus-root', str(tmp_path / 'corpus'),
           '--evidence-root', 'evidence', '--review', str(source),
           '--output', 'references/review.json', *extra]
    result = subprocess.run(cmd, capture_output=True, text=True)
    if not success:
        assert result.returncode != 0, result.stdout
        return result.stderr
    assert result.returncode == 0, result.stderr
    path = tmp_path / 'corpus/references/review.json'
    receipt = json.loads(result.stdout)
    assert receipt['sha256'] == hashlib.sha256(path.read_bytes()).hexdigest()
    data = json.loads(path.read_text())
    assert data['path_normalization']['source_review_sha256'] == hashlib.sha256(source.read_bytes()).hexdigest()
    return data, receipt


def test_all_referenced_artifacts_counted_and_verified(tmp_path, review):
    root = tmp_path / 'corpus'
    review.update(supporting_source_artifacts=[evidence(root, 'payloads/supp.pdf')],
                  corrigendum_pdf=evidence(root / 'evidence', 'correction.pdf'),
                  corrigendum_page_images=[evidence(root / 'evidence', 'corrected.png', visually_inspected=True)])
    data, receipt = run(tmp_path, review)
    assert receipt['verified_artifacts'] == 5
    assert data['supporting_source_artifacts'][0]['path'] == 'payloads/supp.pdf'
    assert data['corrigendum_pdf']['path'] == 'evidence/correction.pdf'
    assert data['corrigendum_page_images'][0]['path'] == 'evidence/corrected.png'
    dest = root / 'references/review.json'
    old = dest.read_bytes()
    for artifact in ['evidence/correction.pdf', 'evidence/corrected.png', 'payloads/supp.pdf',
                     'evidence/page.png', 'evidence/article.pdf']:
        path = root / artifact
        saved = path.read_bytes()
        path.write_bytes(b'drift')
        assert 'hash mismatch' in run(tmp_path, review, success=False)
        assert dest.read_bytes() == old
        path.write_bytes(saved)


@pytest.mark.parametrize('format_', ['artifacts', 'files', 'text'])
def test_review_roster_and_page_manifest(tmp_path, review, format_):
    page = review.pop('page_images')[0]
    review['original_page_review'] = dict(original_page_read_complete=True,
        page_images=[dict(path=page['path'], physical_page=7)], physical_pages_visually_inspected=[7])
    manifest = tmp_path / ('hashes.txt' if format_ == 'text' else 'manifest.json')
    if format_ == 'text':
        manifest.write_text(f"{page['sha256']}  {page['path']}\n")
    else:
        manifest.write_text(json.dumps({format_: [page]}))
    data, _ = run(tmp_path, review, '--manifest', str(manifest))
    assert data['page_images'][0] == dict(page, path='evidence/page.png', physical_page=7)
    review['original_page_review']['physical_pages_visually_inspected'] = [8]
    assert 'visual inspection' in run(tmp_path, review, '--manifest', str(manifest), success=False)


def test_article_and_supplement_have_separate_review_counts(tmp_path, review):
    root = tmp_path / 'corpus/evidence'
    first = review.pop('page_images')[0]
    second = evidence(root, 'supplement.png')
    review['identity_version_and_hash'] = dict(original_main_pdf=review.pop('original_pdf'),
                                               publisher_supplement=evidence(root, 'supplement.pdf'))
    review['original_page_visual_review'] = dict(
        original_page_read_complete=True, main_page_images=[first['path']],
        main_pages_rendered_and_visually_inspected=1, supplement_page_images=[second['path']],
        supplement_pages_rendered_and_visually_inspected=1)
    manifest = tmp_path / 'manifest.json'
    manifest.write_text(json.dumps({'artifacts': [first, second]}))
    data, receipt = run(tmp_path, review, '--manifest', str(manifest))
    assert receipt['verified_artifacts'] == 4
    assert [p['source_component'] for p in data['page_images']] == ['article', 'supplement']
    for count in [None, 0, True, 2]:
        review['original_page_visual_review']['supplement_pages_rendered_and_visually_inspected'] = count
        assert 'visual inspection' in run(tmp_path, review, '--manifest', str(manifest), success=False)


@pytest.mark.parametrize('flag', [False, 'false', 1, None])
def test_page_requires_recorded_inspection(tmp_path, review, flag):
    page = review['page_images'][0]
    if flag is None:
        del page['visually_inspected']
    else:
        page['visually_inspected'] = flag
    review['original_page_review'] = {'original_page_read_complete': True}
    assert 'visual inspection' in run(tmp_path, review, success=False)
    assert not (tmp_path / 'corpus/references').exists()


def test_manifest_disagreement_cannot_be_ignored(tmp_path, review):
    page = review['page_images'][0]
    manifest = tmp_path / 'manifest.json'
    bad = dict(page, sha256='0' * 64)
    for entries in ([bad], [page, bad]):
        manifest.write_text(json.dumps({'files': entries}))
        assert 'manifest' in run(tmp_path, review, '--manifest', str(manifest), success=False)
        assert not (tmp_path / 'corpus/references').exists()


@pytest.mark.parametrize('field', ['--output', '--evidence-root', 'artifact'])
@pytest.mark.parametrize('escape', ['absolute', 'parent', 'symlink', 'windows'])
def test_corpus_confinement(tmp_path, review, field, escape):
    outside = tmp_path / 'outside'
    outside.mkdir()
    target = outside / 'original'
    target.write_bytes(b'original')
    base = tmp_path / 'corpus'
    if field == 'artifact':
        base /= 'evidence'
    (base / 'link').symlink_to(outside, target_is_directory=True)
    value = {'absolute': str(target), 'parent': '../outside/original',
             'symlink': 'link/original', 'windows': r'C:\outside\original'}[escape]
    if field == 'artifact':
        review['original_pdf'].update(path=value, sha256=hashlib.sha256(b'original').hexdigest())
        args = []
    else:
        args = [field, value]
    assert 'path' in run(tmp_path, review, *args, success=False)
    assert target.read_bytes() == b'original'
    assert not (tmp_path / 'corpus/references').exists()


def test_output_must_not_replace_a_verified_artifact(tmp_path, review):
    pdf = tmp_path / 'corpus/evidence/article.pdf'
    old = pdf.read_bytes()
    assert 'overwrite' in run(tmp_path, review, '--output', 'evidence/article.pdf', success=False)
    assert pdf.read_bytes() == old


def test_reviewed_page_count_is_bound_to_its_own_roster(tmp_path, review):
    page = review.pop('page_images')[0]
    manifest = tmp_path / 'hashes.json'
    manifest.write_text(json.dumps({'files': [page]}))
    review['original_page_review'] = dict(
        page_images=[page['path']], original_page_read_complete=True,
        original_pages_visually_inspected=1)
    data, _ = run(tmp_path, review, '--manifest', str(manifest))
    assert data['page_images'][0]['visually_inspected'] is True
    review['original_page_review']['page_images'] = [dict(page, visually_inspected=False)]
    assert 'visual inspection' in run(tmp_path, review, '--manifest', str(manifest), success=False)


def test_output_cannot_alias_the_input_review(tmp_path, review):
    source = tmp_path / 'review.json'
    source.write_text(json.dumps(review))
    alias = tmp_path / 'corpus/alias'
    alias.hardlink_to(source)
    assert 'overwrite' in run(tmp_path, review, '--output', 'alias', success=False)
    assert json.loads(source.read_text()) == review
