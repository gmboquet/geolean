from fractions import Fraction
import json
from pathlib import Path
import tarfile

import pytest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.registered_fem_native import render_source


FIXTURES = Path(__file__).parent / "fixtures/e2e_registered_fem"
DOCUMENTS = ("numerical", "request", "registration", "affine", "history", "publication")


@pytest.fixture
def documents():
    pins = json.loads((FIXTURES / "identities.json").read_bytes())
    with tarfile.open(FIXTURES / "development-inputs.tar.gz") as archive:
        originals = {name: archive.extractfile(name + ".json").read() for name in DOCUMENTS}
    assert {name + ".json": raw_digest(raw) for name, raw in originals.items()} == pins
    return originals


def render(documents):
    return render_source(
        *(documents[name] for name in DOCUMENTS), budget=Budget(),
        coordinate_radius=Fraction(1, 6), discrete_output=Fraction(1, 12),
        lower=Fraction(-47, 24), upper=Fraction(49, 24),
    )


def test_registered_generator_binds_the_six_original_inputs(documents):
    source, useful = render(documents)
    assert useful
    assert raw_digest(documents["registration"]) in source
    assert raw_digest(documents["affine"]) in source
    assert "historyBytes publicationBytes MixedSquareInput.expected true" in source


@pytest.mark.parametrize(
    ("name", "field", "value", "code"),
    [
        ("request", "energy_error_bound", "3/1", "REGISTERED_FEM_RECORD_CUSTODY"),
        ("affine", "initial_time", "1/10", "REGISTERED_FEM_RECORD_CUSTODY"),
        ("history", "output_tolerance", "1/20", "REGISTERED_TRAJECTORY_CUSTODY"),
    ],
)
def test_registered_source_custody_rejects_substitutions(documents, name, field, value, code):
    changed = decode(documents[name])
    changed[field] = value
    documents[name] = canonical(changed)
    with pytest.raises(VerificationError) as failure:
        render(documents)
    assert failure.value.code == code
