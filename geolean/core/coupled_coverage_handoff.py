"""Portable identities for the two independently replayed coupled-coverage proofs."""

from hashlib import sha256
from pathlib import Path
import re

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_library import MAX_OBJECT_BYTES

FORMAT = "geolean-coupled-witnessed-coverage-handoff/1"
MANIFEST = "handoff.json"
MAX_MANIFEST_BYTES = 1024 * 1024
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_FILES = ("Preflight.lean", "Preflight.olean", "Proof.lean", "Proof.olean", "report.json")
_CHECKER = ("checker_build", "registry", "environment_sha256", "compiler_sha256", "library_binding_sha256")
_FIELDS = ("format", "selection", "study", "campaign", "statistics_sha256", "statistical_documents_sha256",
           "checker", "files")


def checker_identity(evidence):
    return {
        "checker_build": evidence["checker_build"],
        "registry": evidence["registry"],
        "environment_sha256": evidence["proof_environment"]["manifest_sha256"],
        "compiler_sha256": evidence["input_command"]["compiler_sha256"],
        "library_binding_sha256": evidence["owned_library"]["requested_binding_sha256"],
    }


def build_manifest(receipt, report):
    gate = receipt["preflight"]["kernel_evidence"]
    completed = receipt["kernel_evidence"]
    documents = receipt["statistical_documents_sha256"]
    return {
        "format": FORMAT, "selection": receipt["selection"], "study": receipt["preflight"]["originals"],
        "campaign": receipt["campaign"], "statistics_sha256": documents["statistics"],
        "statistical_documents_sha256": documents, "checker": checker_identity(gate),
        "files": {
            "Preflight.lean": gate["proof_source_sha256"],
            "Preflight.olean": gate["proof_object_sha256"],
            "Proof.lean": completed["proof_source_sha256"],
            "Proof.olean": completed["proof_object_sha256"],
            "report.json": raw_digest(report),
        },
    }


def _read(path, selected, maximum, code):
    require(type(selected) is str and _DIGEST.fullmatch(selected), code, path.name)
    require(path.is_file() and not path.is_symlink(), code, path.name)
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(0 < len(raw) <= maximum and raw_digest(raw) == selected, code, path.name)
    return raw


def _digests(value):
    return type(value) is dict and all(type(pin) is str and _DIGEST.fullmatch(pin) for pin in value.values())


def read_manifest(directory, selected, selection, limits):
    raw = _read(Path(directory) / MANIFEST, selected, min(limits.bytes, MAX_MANIFEST_BYTES),
                "COUPLED_HANDOFF_DIGEST")
    manifest = decode(raw, limits)
    require(type(manifest) is dict and manifest.keys() == set(_FIELDS) and manifest["format"] == FORMAT
            and canonical(manifest, limits) == raw, "COUPLED_HANDOFF_FORMAT")
    require(manifest["selection"] == selection, "COUPLED_HANDOFF_SELECTION")
    files, checker, documents, study = (manifest[key] for key in
                                        ("files", "checker", "statistical_documents_sha256", "study"))
    require(_digests(files) and files.keys() == set(_FILES)
            and _digests(checker) and checker.keys() == set(_CHECKER)
            and _digests(documents) and "statistics" in documents and "procedure" in documents
            and documents["statistics"] == manifest["statistics_sha256"]
            and type(study) is dict and documents["procedure"] == study.get("procedure_sha256"), "COUPLED_HANDOFF_FORMAT")
    return manifest


def verify_files(directory, manifest, budget):
    """Measure the retained files after the independent witness and proof checks.

    Retained input code and objects may contain confirmation results. No
    retained proof file is loaded into the verifier's compiler.
    """
    for name, selected in manifest["files"].items():
        maximum = MAX_OBJECT_BYTES if name.endswith(".olean") else budget.limits.bytes
        path = Path(directory) / name
        require(path.is_file() and not path.is_symlink(), "COUPLED_HANDOFF_ARTIFACT", name)
        measured, size = sha256(), 0
        with path.open("rb") as stream:
            while block := stream.read(1024 * 1024):
                budget.tick()
                size += len(block)
                require(size <= maximum, "COUPLED_HANDOFF_ARTIFACT", name)
                measured.update(block)
        require(size > 0 and "sha256:" + measured.hexdigest() == selected, "COUPLED_HANDOFF_ARTIFACT", name)
