from contextlib import contextmanager
from types import SimpleNamespace

import pytest

from geolean.core import owned_library
from geolean.core.budget import Budget
from geolean.core.errors import VerificationError
from geolean.core.lean_bridge import LeanInstallation
from geolean.core.owned_kernel import check_owned_source


def test_input_replay_requires_a_named_axiom_audit(tmp_path):
    backend = object.__new__(LeanInstallation)
    with pytest.raises(VerificationError, match="INPUT_AXIOM_POLICY"):
        check_owned_source(backend, ["GeoLean.Finite"], [], [],
                           "theorem incomplete : False := by sorry", tmp_path / "Input.lean", Budget())


def test_export_is_invisible_until_the_environment_lease_closes(tmp_path, monkeypatch):
    sources = tmp_path / "source"
    methods = sources / "GeoLean"
    methods.mkdir(parents=True)
    (methods / "Root.lean").write_text("import GeoLean.Leaf\n")
    (methods / "Leaf.lean").write_text("def value : Nat := 1\n")
    cohort = tmp_path / "objects"
    cohort.mkdir()
    destination = tmp_path / "published"

    @contextmanager
    def session(_budget):
        yield
        assert not destination.exists()
        raise VerificationError("ENVIRONMENT_INTEGRITY")

    @contextmanager
    def cohort_use(_backend, modules, _methods, _budget):
        assert modules == ("GeoLean.Leaf", "GeoLean.Root")
        yield SimpleNamespace(_root=cohort, _metadata={"binding": {}}, receipt={})

    backend = SimpleNamespace(sources=sources, session=session)
    monkeypatch.setattr(owned_library, "owned_library", cohort_use)
    monkeypatch.setattr(owned_library, "read_approved", lambda *args: None)
    with pytest.raises(VerificationError, match="ENVIRONMENT_INTEGRITY"):
        owned_library.build_library(backend, ["GeoLean.Root"], [], destination)
    assert not destination.exists()
    assert not list(tmp_path.glob(".geolean-library-export-*"))
