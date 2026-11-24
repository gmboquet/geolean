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


@pytest.mark.parametrize("timing", ["before_reuse", "at_exit", "after_input_rejection"])
def test_full_approved_cohort_binding_survives_only_with_every_original(tmp_path, timing):
    sources = tmp_path / "sources"
    sources.mkdir()
    root = sources / "GeoLean"
    root.mkdir()
    requested, extra = "GeoLean.Selected", "GeoLean.Extra"
    (root / "Selected.lean").write_bytes(b"def selected : Nat := 1\n")
    extra_source = root / "Extra.lean"
    extra_source.write_bytes(b"def extra : Nat := 2\n")
    replacement = tmp_path / "outside.lean"
    replacement.write_bytes(extra_source.read_bytes())
    backend = SimpleNamespace(
        sources=sources,
        proof_environment=SimpleNamespace(identity="sha256:" + "a" * 64),
        compiler_digest="sha256:" + "b" * 64,
        proof_command=lambda: ["lean", "-j", "1"],
        version="fixture compiler",
        compiler_measurements=None,
        library_cache=tmp_path / "idle",
        _session_depth=1,
        _owned_libraries={},
        _approved_owned_catalog=None,
    )
    budget = Budget()
    modules = [requested, extra]
    cohort_binding = owned_library.binding(backend, modules, [])
    approval = tmp_path / "approved"
    inventory, compilations = {}, []
    for module in modules:
        path = approval / "objects" / owned_library.object_name(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        raw = ("fixture object for " + module).encode()
        path.write_bytes(raw)
        pin = owned_library.raw_digest(raw)
        inventory[module] = {"bytes": len(raw), "sha256": pin}
        compilations.append({
            "module": module, "compiler": backend.version, "source_sha256": cohort_binding["sources"][module],
            "object_sha256": pin, "accepted": True, "exit_code": 0, "diagnostics_b64": "",
        })
    manifest = owned_library.canonical({
        "format": owned_library.FORMAT, "binding": cohort_binding, "objects": inventory,
        "compilations": compilations,
    })
    (approval / "manifest.json").write_bytes(manifest)
    backend._approved_owned_library = (approval, owned_library.raw_digest(manifest))
    chosen_binding = owned_library.binding(backend, [requested], [])

    def substitute_extra_source():
        extra_source.unlink()
        extra_source.symlink_to(replacement)
        assert owned_library.binding(backend, [requested], []) == chosen_binding

    with owned_library.owned_library(backend, [requested], [], budget) as first:
        assert first.receipt["origin"] == "host-pinned-import"
        assert first.receipt["modules"] == 2
    assert first._root.is_dir()

    if timing == "before_reuse":
        substitute_extra_source()
    with pytest.raises(VerificationError, match="LEAN_SOURCE_MISSING"):
        with owned_library.owned_library(backend, [requested], [], budget):
            assert timing != "before_reuse"
            substitute_extra_source()
            if timing == "after_input_rejection":
                raise VerificationError("INPUT_KERNEL_REJECTED")

    assert backend._owned_libraries == {}
    assert backend.library_cache == tmp_path / "idle"
    assert not first._root.exists()
