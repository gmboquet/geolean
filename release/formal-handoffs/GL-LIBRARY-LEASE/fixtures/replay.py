"""Run the exact approved owned-library lease fixture under a frozen GeoLean tree."""

from argparse import ArgumentParser
import json
from pathlib import Path

from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.identity import build_identity
from geolean.core.lean_bridge import LeanInstallation
from geolean.core.owned_kernel import check_owned_source
from geolean.core.owned_library import (
    CATALOG_FORMAT, binding, build_library, object_name, read_approved, read_approved_catalog,
)
from geolean.core.proof_environment import file_hash


REQUESTED = ["GeoLean.Proof.Logic"]
PROVISIONED = [*REQUESTED, "GeoLean.Wire.StrictJson"]
METHODS = ["GeoLean.Scientific.Shared.Logic.mem_merge"]
DECLARATIONS = ["GeoLeanOwnedLibraryFixture.accepted"]
COMPILER = "sha256:9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437"


def backend(args, **approval):
    root = args.bundle / "data"
    result = LeanInstallation(
        root / "toolchain/bin/lean", root / "project/.lake/packages", environment_root=root,
        environment_manifest=args.bundle / "manifest.json", expected_environment=args.environment,
        timeout=180, measure_compiler=True, **approval,
    )
    assert result.compiler_digest == COMPILER
    return result


def identity_rows(installation):
    return [{
        key: row[key] for key in (
            "sequence", "kind", "compiler_sha256", "environment_sha256", "source_sha256", "object_sha256",
            "returncode", "timed_out", "wall_nanoseconds", "user_cpu_nanoseconds", "system_cpu_nanoseconds",
            "peak_memory_bytes", "timeout_nanoseconds", "diagnostics_sha256", "execution_sha256",
        )
    } for row in installation.compiler_measurements]


def write(path, document):
    path.write_text(json.dumps(document, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def prepare(args):
    catalog = args.out / "catalog"
    catalog.mkdir()
    installation = backend(args)
    prototype = args.out / "build"
    report = build_library(installation, PROVISIONED, METHODS, prototype, Budget(Limits(seconds=240)))
    library_pin = report["artifact_manifest_sha256"]
    library = catalog / library_pin.removeprefix("sha256:")
    prototype.rename(library)
    selected = binding(installation, PROVISIONED, METHODS)
    material = read_approved(library, library_pin, selected, Budget())
    assert set(material["objects"]) == set(PROVISIONED)
    catalog_bytes = canonical({"format": CATALOG_FORMAT, "libraries": {report["binding_sha256"]: library_pin}})
    (catalog / "catalog.json").write_bytes(catalog_bytes)
    catalog_pin = raw_digest(catalog_bytes)
    assert read_approved_catalog(catalog, catalog_pin)[1] == {report["binding_sha256"]: library_pin}
    return {
        "compiler": installation.compiler_digest, "environment": installation.proof_environment.receipt(),
        "checker_build": build_identity(), "approval_pins": {"library": library_pin, "catalog": catalog_pin},
        "manifest": material, "export_receipt": report, "observed_compilations": identity_rows(installation),
    }


def prove(installation, proof, name, args, budget, modules=REQUESTED):
    result = check_owned_source(
        installation, modules, METHODS, DECLARATIONS, proof, args.out / f"{name}.lean", budget,
    )
    assert result["kernel_checked"] and result["per_input_kernel_proof"]
    assert result["proof_source_sha256"] == raw_digest(proof.encode("utf-8"))
    assert result["owned_library"]["input_proof_reused"] is False
    assert all(item["printed"] and item["passed"] for item in result["input_audits"].values())
    assert all(item["printed"] and item["passed"] for item in result["method_audits"].values())
    return result


def read_pins(args):
    pins = json.loads(args.pins.read_bytes())
    catalog_root, catalog = read_approved_catalog(args.catalog, pins["catalog"])
    assert len(catalog) == 1 and list(catalog.values()) == [pins["library"]]
    return catalog_root / pins["library"].removeprefix("sha256:"), pins


def replay(args):
    library, pins = read_pins(args)
    installation = backend(args, owned_library=library, owned_library_digest=pins["library"])
    selected_binding = binding(installation, PROVISIONED, METHODS)
    material = read_approved(library, pins["library"], selected_binding, Budget())
    assert raw_digest(canonical(material["binding"])) == next(iter(read_approved_catalog(args.catalog, pins["catalog"])[1]))
    proof = args.proof.read_bytes().decode("utf-8")
    measurement_budget = Budget(Limits(seconds=240))
    with installation.session(measurement_budget):
        first = prove(installation, proof, "FirstInput", args, measurement_budget)
        assert first["owned_library"]["origin"] == "host-pinned-import"
        assert first["owned_library"]["modules"] == 2 and first["owned_library"]["requested_modules"] == 1
        (entry,) = installation._owned_libraries.values()
        copied = entry["root"]
        if args.action == "negative":
            control = mutation_control(args, installation, material, first, proof, measurement_budget, copied)
        else:
            second = prove(installation, proof, "SecondInput", args, measurement_budget)
            assert second["owned_library"]["origin"] == "local-cohort-reuse"
            assert first["compiler_execution_sha256"] != second["compiler_execution_sha256"]
            assert first["proof_source_sha256"] == second["proof_source_sha256"]
            assert (args.out / "FirstInput.olean").is_file() and (args.out / "SecondInput.olean").is_file()
    observed = {"ambient_checker_build": build_identity(), "first": first,
                "compiled_copy": material["objects"], "measurements": identity_rows(installation)}
    assert [row["kind"] for row in observed["measurements"]] == (
        ["input"] if args.action == "negative" else ["input", "input"])
    if args.action == "negative":
        return {**observed, "control": control}
    approved_catalog = backend(args, owned_library_catalog=args.catalog, owned_library_catalog_digest=pins["catalog"])
    sample = prove(approved_catalog, proof, "CatalogInput", args, Budget(Limits(seconds=240)), PROVISIONED)
    assert sample["owned_library"]["origin"] == "host-pinned-import"
    assert sample["owned_library"]["requested_binding_sha256"] == sample["owned_library"]["binding_sha256"]
    return {**observed, "second": second, "catalog_input": sample,
            "catalog_input_measurement": identity_rows(approved_catalog)}


def mutation_control(args, installation, material, first, proof, budget, copied):
    changed = installation.sources / Path(object_name(PROVISIONED[1])).with_suffix(".lean")
    assert changed.is_file() and not changed.is_symlink()
    outside = args.out / "OutsideSource.lean"
    original = changed.read_bytes()
    outside.write_bytes(original)
    selected_subset = binding(installation, REQUESTED, METHODS)
    original_build = build_identity()
    changed.unlink()
    changed.symlink_to(outside.resolve())
    try:
        assert not changed.resolve().is_relative_to(installation.sources)
        assert file_hash(changed) == material["binding"]["sources"][PROVISIONED[1]] == file_hash(outside)
        assert build_identity() == original_build and binding(installation, REQUESTED, METHODS) == selected_subset
        assert all(file_hash(copied / object_name(module)) == row["sha256"]
                   for module, row in material["objects"].items())
        try:
            prove(installation, proof, "BlockedInput", args, budget)
        except VerificationError as error:
            assert error.code == "LEAN_SOURCE_MISSING"
            diagnostic = error.diagnostic()
        else:
            raise AssertionError("The stale extra source reached input replay")
        assert not installation._owned_libraries and not copied.exists()
        assert len(installation.compiler_measurements) == 1
        assert not (args.out / "BlockedInput.lean").exists() and not (args.out / "BlockedInput.olean").exists()
    finally:
        changed.unlink()
        changed.write_bytes(original)
    assert build_identity() == original_build and not changed.is_symlink()
    return {
        "diagnostic": diagnostic, "module": PROVISIONED[1], "original_source_sha256": raw_digest(original),
        "substitution": "Replace only the extra source path with a byte-identical outside symlink.",
        "copied_object_inventory_matched_before_refusal": True,
        "same_checker_and_requested_binding": True,
        "original_approved_manifest_sha256": first["owned_library"]["manifest_sha256"],
        "fresh_input_blocked": True, "invalidated_cohort_removed": True,
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("action", choices=["prepare", "positive", "negative"])
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--environment", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--pins", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    report = prepare(args) if args.action == "prepare" else replay(args)
    write(args.out / "observed.json", report)


if __name__ == "__main__":
    main()
