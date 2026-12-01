#!/usr/bin/env python3
"""Replay the coupled-coverage proof from the selected SciCert original publication."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core import coupled_coverage_handoff, owned_library, proof_environment, shared_study_coverage_native
from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_bridge import LeanInstallation
from geolean.core.store import ContentStore
from tools import replay_e2e_forward, replay_e2e_identification, replay_witnessed_campaign
from tools.replay_fixed_campaign import verify_signature


FORMAT = "scicert-e2e-statistical-coverage-original-publication/1"
RELEASE_FORMAT = "scicert-w49-e2e-campaign-release/1"
IMPORTS_FORMAT = "scicert-e2e-statistical-coverage-geolean-imports/2"
REQUEST_TASK = "PROOF-REQUEST-E2E-STATISTICAL-COVERAGE"
_CODE = "SCICERT_STATISTICAL_PUBLICATION"
_MAX_ORIGINAL = 64 * 1024 * 1024
_MAX_METADATA = 1024 * 1024
_DOCUMENTS = ("projection", "request", "transcript", "outcomes", "execution", "procedure", "statistics")
_LINKS = {
    "forward_inventory": "forward_inventory_sha256", "inverse_inventory": "inverse_inventory_sha256",
    "inverse_request": "inverse_request_sha256", "identification": "identification_sha256",
}
_EARLY = ("approval", "local_trust", "review_envelope", "review_payload", "review_signature", "selection",
          "preflight", "campaign_release", "law", "proof_request", "execution", "procedure")
_REFINED_EARLY = ("authorization", "capture_metadata", "native_preflight", "capture_authority",
                  "parent_proof_request")
_LEGACY_CLAIMS = {"preflight": "CoupledPublicationPreflightInput.checked",
                  "publication": "CoupledWitnessedCoverageInput.certified"}
REFINED_CLAIMS = {"preflight": "RegisteredRefinedCoveragePreflight.prospective_checked",
                  "publication": "RegisteredRefinedCoverageOutcome.certified"}
_PROTECTED = ("ledger", "report", "outcomes", "statistics")
_REVIEW = "scicert-w49-witnessed-acquisition-law-review/1"
_MEASURE = "product-uniform-u64-on-ordered-confirmation-slots/v1"
_REVIEW_ROLES = {"ledger": "ledger", "ledger_report": "report", "law": "law", "procedure": "procedure",
                 "outcomes": "outcomes", "statistical_publication": "statistics"}
_SHA256 = re.compile(r"sha256:[0-9a-f]{64}")


def _pin(value):
    return type(value) is str and _SHA256.fullmatch(value) is not None


def _document(value, code):
    require(type(value) is dict, code)
    return value


@dataclass(frozen=True)
class StatisticalPublication:
    root: Path
    sha256: str
    marker: dict

    def path(self, role):
        hexdigest = self.marker["roles"][role]["sha256"][7:]
        path = self.root / hexdigest[:2] / hexdigest[2:]
        require(not path.is_symlink() and path.resolve().is_relative_to(self.root), _CODE + "_PATH", role)
        return path

    def read(self, role, *, protected=()):
        ref = self.marker["roles"][role]
        raw = replay_witnessed_campaign.measured(self.path(role), ref["sha256"], ref["bytes"], protected=protected)
        require(len(raw) == ref["bytes"], _CODE + "_LENGTH", role)
        return raw


def read_publication(path, expected_sha256, expected_request):
    """Select only the manifest, leaving all requested originals unopened."""
    code = _CODE + "_SELECTION"
    path = Path(path)
    require(_pin(expected_sha256) and _pin(expected_request) and path.is_file() and not path.is_symlink(), code)
    raw = replay_witnessed_campaign.measured(path, expected_sha256, _MAX_METADATA)
    marker = _document(decode(raw), code)
    require(raw == canonical(marker) and marker.get("format") == FORMAT
            and marker.get("status") == "ORIGINALS_PREPARED_FOR_FORMAL_REPLAY"
            and marker.get("kernel_checked") is False and marker.get("coverage_established") is False, code)
    candidate = _document(marker.get("candidate"), code)
    require(set(candidate) == {"source_digest", "build_digest", "registry_digest"} and all(map(_pin, candidate.values()))
            and type(marker.get("source_commit")) is str and re.fullmatch(r"[0-9a-f]{40}", marker["source_commit"])
            and all(_pin(marker.get(key)) for key in ("protocol_identity", "preflight_sha256", "release_sha256")), code)
    roles = _document(marker.get("roles"), code)
    require({*_EARLY, *_PROTECTED, *_DOCUMENTS, *_LINKS} <= roles.keys() and len(roles) <= 64, code)
    for role, ref in roles.items():
        require(type(ref) is dict and set(ref) == {"sha256", "bytes"} and _pin(ref["sha256"])
                and type(ref["bytes"]) is int and 0 < ref["bytes"] <= _MAX_ORIGINAL, code, role)
    require(sum(ref["bytes"] for ref in roles.values()) <= 512 * 1024 * 1024, code)
    require(marker.get("selection") == {pin: roles[role]["sha256"] for role, pin in _LINKS.items()}
            and marker.get("statistical_documents_sha256") == {role: roles[role]["sha256"] for role in _DOCUMENTS}
            and roles["proof_request"]["sha256"] == expected_request
            and roles["preflight"]["sha256"] == marker["preflight_sha256"]
            and roles["campaign_release"]["sha256"] == marker["release_sha256"], code)
    root = path.parent.resolve(strict=True) / "store/attachment"
    require(root.is_dir() and root.resolve(strict=True) == root, _CODE + "_STORE")
    return StatisticalPublication(root, expected_sha256, marker)


def _authenticate_refinement(request, marker, release_roles, early, preflight, law):
    code = _CODE + "_REFINEMENT"
    roles = marker["roles"]
    require(all(role in early for role in _REFINED_EARLY), code)
    require(all(release_roles.get(role) == roles[role] for role in
                ("authorization", "capture_metadata", "native_preflight", "proof_request", "capture_authority")), code)
    scope = _document(request.get("refined_full_gain"), code)
    native = _document(decode(early["native_preflight"]), code)
    selected_refs = {
        "draft_selection_sha256": preflight.get("selection_sha256"),
        "draft_preflight_sha256": roles["preflight"]["sha256"],
        "procedure_sha256": roles["procedure"]["sha256"],
        "execution_sha256": roles["execution"]["sha256"],
        "observed_native_preflight_sha256": roles["native_preflight"]["sha256"],
        "proposal_sha256": preflight.get("sampler_proposal_sha256"),
        "law_sha256": law["identity"],
    }
    require(all(_pin(pin) and scope.get(key) == pin for key, pin in selected_refs.items())
            and scope.get("source_candidate") == preflight.get("candidate")
            and type(preflight.get("candidate")) is dict
            and preflight["candidate"].keys() == marker["candidate"].keys()
            and all(_pin(pin) for pin in preflight["candidate"].values())
            and all(preflight["candidate"][key] == marker["candidate"][key] for key in
                    ("source_digest", "registry_digest"))
            and scope.get("source_commit") == marker["source_commit"], code)
    request_originals = _document(scope.get("originals"), code)
    parent = _document(request_originals.get("parent_proof_request"), code)
    require(all(parent.get(key) == value for key, value in roles["parent_proof_request"].items())
            and preflight["roles"].get("proof_request") == roles["parent_proof_request"], code)
    observed = _document(native.get("native_observation"), code)
    audit = _document(native.get("named_audits"), code).get(REFINED_CLAIMS["preflight"])
    require(preflight.get("status") == "REFINED_FULL_GAIN_SOURCE_PREPARED"
            and native.get("format") == "geolean-e2e-refined-full-gain-preflight/1"
            and native.get("status") == "NATIVE_READY" and native.get("theorem") == REFINED_CLAIMS["preflight"]
            and native.get("outcomes_accessed") is False and native.get("coverage_established") is False
            and native.get("preflight_sha256") == selected_refs["draft_preflight_sha256"]
            and native.get("procedure_sha256") == selected_refs["procedure_sha256"]
            and native.get("source_roles") == preflight["roles"]
            and type(audit) is dict and audit.get("printed") is True and audit.get("passed") is True
            and observed.get("typed_checkpoint") is True and observed.get("observed") is True
            and observed.get("outcomes_accessed") is False, code)
    authorization = _document(decode(early["authorization"]), code)
    originals = _document(authorization.get("originals"), code)
    capture = _document(decode(early["capture_metadata"]), code)
    require(authorization.get("status") == "SELECTED_NATIVE_PREFLIGHT_AUTHORIZES_FIXED_ROSTER"
            and authorization.get("protocol_identity") == marker["protocol_identity"]
            and authorization.get("procedure_sha256") == selected_refs["procedure_sha256"]
            and authorization.get("law_identity") == selected_refs["law_sha256"]
            and authorization.get("outcomes_accessed") is False
            and all(originals.get(role) == roles[role] for role in
                    ("proof_request", "native_preflight", "preflight", "procedure", "execution"))
            and originals.get("authority") == roles["capture_authority"]
            and capture.get("status") == "SEALED_W49_ORIGINALS_PENDING_RELEASE"
            and capture.get("authorization") == roles["authorization"]
            and capture.get("request") == roles["request"], code)


def _authenticate_release(publication, early):
    marker, roles = publication.marker, publication.marker["roles"]
    code = _CODE + "_RELEASE"
    request = _document(decode(early["proof_request"]), code)
    expected_claims = REFINED_CLAIMS if "native_preflight" in roles else _LEGACY_CLAIMS
    require(request.get("format") == "scicert-formal-proof-request/1" and request.get("task_id") == REQUEST_TASK
            and request.get("requested_handoff") == "GL-E2E-STATISTICAL-COVERAGE-HANDOFF"
            and request.get("proof_roots") == expected_claims, code)
    release = _document(decode(early["campaign_release"]), code)
    require(release.get("format") == RELEASE_FORMAT and release.get("status") == "AUTHENTICATED_ORIGINALS_RELEASED"
            and all(release.get(key) == marker[key] for key in ("candidate", "source_commit", "protocol_identity", "preflight_sha256")), code)
    release_roles = _document(release.get("roles"), code)
    shared_roles = {*_DOCUMENTS, *_PROTECTED, *_EARLY} - {"campaign_release", "proof_request"}
    require(all(release_roles.get(role) == roles[role] for role in shared_roles), code)
    campaign = _document(marker.get("campaign"), code)
    selected = {"campaign": campaign, "statistics_sha256": roles["statistics"]["sha256"]}
    require(release.get("campaign_release") == selected and campaign.get("approval_sha256") == roles["approval"]["sha256"]
            and campaign.get("original_sha256") == {role: roles[role]["sha256"] for role in replay_witnessed_campaign.FILES}
            and _pin(campaign.get("local_trust_sha256")), code)
    preflight = _document(decode(early["preflight"]), code)
    procedure = _document(decode(early["procedure"]), code)
    law = _document(procedure.get("law"), code)
    preflight_roles = _document(preflight.get("roles"), code)
    require(preflight.get("format") == "scicert-e2e-statistical-coverage-preflight/1"
            and preflight.get("outcomes_accessed") is False
            and preflight.get("protocol_identity") == marker["protocol_identity"]
            and procedure.get("protocol_sha256") == marker["protocol_identity"]
            and _pin(law.get("identity")) and law["identity"] == preflight.get("law_identity") == release.get("law_identity")
            and law["identity"] == raw_digest(canonical({key: value for key, value in law.items() if key != "identity"}))
            and canonical(law) == early["law"]
            and all(preflight_roles.get(role) == roles[role] for role in ("execution", "procedure", *_LINKS)), code)
    if expected_claims == REFINED_CLAIMS:
        _authenticate_refinement(request, marker, release_roles, early, preflight, law)
    else:
        require(preflight.get("status") != "REFINED_FULL_GAIN_SOURCE_PREPARED"
                and preflight.get("candidate") == marker["candidate"], code)

    code = _CODE + "_REVIEW"
    approval = _document(decode(early["approval"]), code)
    local = _document(decode(early["local_trust"]), code)
    issuers = _document(local.get("issuers"), code)
    plan, _, unavailable = replay_witnessed_campaign.word_plan(approval, issuers)
    as_of, expires, now = local.get("as_of"), local.get("expires_at"), approval["now"]
    require(type(as_of) is int and type(expires) is int and 0 <= as_of <= now <= expires
            and now - as_of <= approval["max_age"], code)
    chosen = _document(decode(early["selection"]), code)
    envelope = _document(decode(early["review_envelope"]), code)
    external = approval["trust_snapshot"]["issuers"]
    signer = chosen.get("reviewer")
    require(type(signer) is str and signer in external and signer not in issuers and signer != plan["issuer"], code)
    reviewer = external[signer]
    key = reviewer["public_key"]
    require(key != external[plan["issuer"]]["public_key"] and all(row["public_key"] != key for row in issuers.values()), code)
    for restriction in ("withdrawn", "advisories"):
        additional = local.get(restriction, [])
        require(type(additional) is list and all(type(item) is str for item in additional), code)
        unavailable.update(additional)
    statement = canonical({"format": _REVIEW, "declared_law_correspondence": _MEASURE,
                           "originals": {role: roles[source]["sha256"] for role, source in _REVIEW_ROLES.items()}})
    subject = raw_digest(statement)
    require(chosen.get("review_subject") == subject and early["review_payload"] == statement
            and unavailable.isdisjoint({subject, signer, key, raw_digest(bytes.fromhex(key)), "issuer:" + signer,
                                       "issuer-key:" + key, *(ref["sha256"] for ref in roles.values())}), code)
    verify_signature((canonical(envelope), statement, early["review_signature"]), subject=subject, purpose="review",
                     signer=signer, issuer=reviewer, latest=approval["now"], label="acquisition-law review")
    witness = _document(campaign.get("witness"), code)
    require(type(witness.get("issued_at")) is int and witness["issued_at"] <= envelope["issued_at"]
            and approval["now"] - envelope["issued_at"] <= approval["max_age"], code)
    return selected


def prepare_campaign(publication, execution, authorize):
    """Authorize the exact release and mathematical preflight before opening result bytes."""
    roles = publication.marker["roles"]
    protected = []
    for role in _PROTECTED:
        path = publication.path(role)
        protected.append((path, roles[role]["sha256"], replay_witnessed_campaign._file_identity(path)))
    roles_to_read = _EARLY
    if "native_preflight" in roles:
        require(set(_REFINED_EARLY) <= roles.keys(), _CODE + "_REFINEMENT")
        roles_to_read += _REFINED_EARLY
    early = {role: publication.read(role, protected=protected) for role in roles_to_read}
    selected = _authenticate_release(publication, early)
    require(execution == early["execution"] and callable(authorize), _CODE + "_EXECUTION")

    def check_preflight(execution_raw, procedure, observed):
        require(observed == selected and procedure == early["procedure"], _CODE + "_CAMPAIGN")
        return authorize(execution_raw, procedure, observed)

    pins = {role: roles[role]["sha256"] for role in replay_witnessed_campaign.FILES}
    documents, witness, campaign = replay_witnessed_campaign.prepare_originals(
        None, pins, publication.path("approval"), roles["approval"]["sha256"], selected["campaign"]["local_trust_sha256"],
        execution=execution, statistics_pin=selected["statistics_sha256"], before_release=check_preflight,
        original_paths={role: publication.path(role) for role in (*replay_witnessed_campaign.FILES, "statistics")},
    )
    require(set(documents) == set(_DOCUMENTS) and campaign == selected["campaign"], _CODE + "_CAMPAIGN")
    for role, raw in documents.items():
        require({"bytes": len(raw), "sha256": raw_digest(raw)} == roles[role]
                and (role not in ("request", "transcript", "projection") or publication.read(role) == raw),
                _CODE + "_ORIGINAL", role)
    return documents, witness, campaign


def retain_return_imports(receipt, store, environment_path, compiler_path):
    """Export the original owned cohort from this replay alongside its measured base."""
    code = _CODE + "_RETAINED_IMPORTS"
    early, completed = receipt["preflight"]["kernel_evidence"], receipt["kernel_evidence"]
    checker = coupled_coverage_handoff.checker_identity(early)
    cohort_pin = early["owned_library"]["manifest_sha256"]
    require(coupled_coverage_handoff.checker_identity(completed) == checker
            and completed["owned_library"]["manifest_sha256"] == cohort_pin, code)
    raw = store.get_attachment(cohort_pin, max_bytes=owned_library.METADATA_LIMITS.bytes)
    cohort = decode(raw, owned_library.METADATA_LIMITS)
    binding = cohort["binding"]
    require(raw == canonical(cohort, owned_library.METADATA_LIMITS)
            and cohort["format"] == owned_library.FORMAT
            and raw_digest(canonical(binding, owned_library.METADATA_LIMITS)) == checker["library_binding_sha256"]
            and binding["base_environment"] == checker["environment_sha256"]
            and all(binding[key] == checker[key] for key in ("compiler_sha256", "checker_build", "registry")), code)

    modules = {}
    for module in binding["modules"]:
        source = binding["sources"][module]
        obj = cohort["objects"][module]
        require(early["method_sources"][owned_library.object_name(module).removesuffix(".olean") + ".lean"] == source
                and 0 < obj["bytes"] <= _MAX_ORIGINAL, code, module)
        store.get_attachment(source, max_bytes=owned_library.MAX_SOURCE_BYTES)
        original = store.get_attachment(obj["sha256"], max_bytes=obj["bytes"])
        require(len(original) == obj["bytes"], code, module)
        modules[module] = {"source_sha256": source, "object_sha256": obj["sha256"]}
    require(bool(modules), code)

    environment = replay_witnessed_campaign.measured(
        environment_path, checker["environment_sha256"], proof_environment.MAX_MANIFEST,
    )
    compiler = replay_witnessed_campaign.measured(compiler_path, checker["compiler_sha256"], _MAX_ORIGINAL)
    store.put_attachment(environment)
    store.put_attachment(compiler)
    return canonical({
        "format": IMPORTS_FORMAT,
        "proof_environment_sha256": checker["environment_sha256"],
        "compiler_sha256": checker["compiler_sha256"],
        "owned_library_manifest_sha256": cohort_pin,
        "modules": modules,
    })


def replay_publication(args):
    publication = read_publication(args.statistical_publication, args.statistical_publication_sha256,
                                   args.statistical_request_sha256)
    chosen = publication.marker["selection"]
    require(all(chosen[pin] == getattr(args, pin) for pin in _LINKS.values()), _CODE + "_BRANCH_SELECTION")
    budget = Budget(Limits(seconds=args.seconds, nodes=250_000))
    forward, forward_inventory = replay_e2e_forward.read_candidate(
        args.forward_inventory, args.forward_inventory_sha256, args.forward_request, args.forward_request_sha256,
        args.forward_source_map, budget=budget,
    )
    require(forward_inventory["source_commit"] == publication.marker["source_commit"], _CODE + "_CANDIDATE")
    bundle = args.bundle.resolve()
    compiler, environment = bundle / "data/toolchain/bin/lean", bundle / "manifest.json"
    destination = args.destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), _CODE + "_OUTPUT_EXISTS")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-statistical-", dir=destination.parent) as directory:
        staging = Path(directory)
        output = staging / "replay"
        store = ContentStore(staging / "store")
        installation = LeanInstallation(
            compiler, bundle / "data/project/.lake/packages",
            environment_root=bundle / "data", environment_manifest=environment,
            expected_environment=args.expected, timeout=args.seconds, measure_compiler=True,
            artifact_directory=store.root,
        )
        receipt = shared_study_coverage_native.replay_coupled(
            args.inverse_inventory, args.inverse_inventory_sha256, args.inverse_request_sha256,
            forward, forward_inventory["custody"], lambda execution, authorize: prepare_campaign(publication, execution, authorize),
            installation, output, budget=budget, proof_request=args.inverse_request,
            expected_identification=args.identification_sha256, forward_inventory=args.forward_inventory,
            expected_forward_inventory=args.forward_inventory_sha256,
        )
        imports = retain_return_imports(receipt, store, environment, compiler)
        (output / "imports.json").write_bytes(imports)
        store.root.rename(output / "store")
        (output / "scicert-statistical-lineage.json").write_bytes(canonical({
            "format": "geolean-scicert-statistical-lineage/1", "publication_sha256": publication.sha256,
            "proof_request_sha256": args.statistical_request_sha256, "candidate": publication.marker["candidate"],
            "source_commit": publication.marker["source_commit"], "selection": chosen,
        }))
        require(not destination.exists() and not destination.is_symlink(), _CODE + "_OUTPUT_EXISTS")
        output.rename(destination)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    replay_e2e_identification.add_selection_arguments(parser)
    parser.add_argument("--statistical-publication", type=Path, required=True)
    parser.add_argument("--statistical-publication-sha256", required=True)
    parser.add_argument("--statistical-request-sha256", required=True)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    try:
        receipt = replay_publication(args)
    except (VerificationError, OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps({"theorem": receipt["theorem"], "destination": str(args.destination),
                      "import_inventory_sha256": raw_digest((args.destination / "imports.json").read_bytes())}))


if __name__ == "__main__":
    main()
