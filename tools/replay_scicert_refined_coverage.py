#!/usr/bin/env python3
"""Replay the released full-gain confirmation on its measured GeoLean proof cohort."""

import argparse
from pathlib import Path
import socket
import subprocess
from tempfile import TemporaryDirectory

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_bridge import LeanInstallation
from tools import replay_scicert_statistical_publication as original
from tools.replay_witnessed_campaign import measured


_CODE = "REFINED_COVERAGE_REPLAY"
_REPORT_LIMIT = 1024 * 1024
_ORIGINAL_LIMIT = 4 * 1024 * 1024
_OBSERVER = "ObserveRefinedCoverageOutcome"
_CHECKED = "RegisteredRefinedCoverageOutcome"
_COHORT_FILE = "common-cohort-receipt.json"


def replay(publication_path, publication_sha256, request_sha256, cohort_dir, cohort_sha256, bundle):
    publication = original.read_publication(publication_path, publication_sha256, request_sha256)
    roles = publication.marker["roles"]
    require("native_preflight" in roles, _CODE + "_PUBLICATION")
    cohort_dir = Path(cohort_dir).resolve(strict=True)
    cohort = decode(measured(cohort_dir / _COHORT_FILE, cohort_sha256, _REPORT_LIMIT))
    require(type(cohort) is dict and cohort.get("format") == "geolean-refined-coverage-common-cohort/1"
            and cohort.get("original_observed_preflight_sha256") == roles["native_preflight"]["sha256"]
            and cohort.get("procedure_sha256") == roles["procedure"]["sha256"]
            and cohort.get("observed_same_prospective_decision") is True
            and cohort.get("confirmation_outcomes_accessed") is False
            and cohort.get("coverage_established") is False, _CODE + "_COHORT")
    execution = measured(cohort_dir / "execution.json", roles["execution"]["sha256"], _ORIGINAL_LIMIT)
    stages = cohort["completion_stages"]
    observer = cohort_dir / f"{_OBSERVER}.lean"
    measured(observer, stages[_OBSERVER]["source_sha256"], _REPORT_LIMIT)
    proof = stages[_CHECKED]
    require(proof["exit_code"] == 0
            and proof["named_audits"][original.REFINED_CLAIMS["publication"]]["passed"] is True,
            _CODE + "_AUDIT")

    bundle = Path(bundle).resolve(strict=True)
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=cohort["proof_environment_sha256"],
    )
    imports = cohort_dir / "imports"
    expected_imports = cohort["prospective_and_completion_imports_sha256"]
    require(type(expected_imports) is dict and 0 < len(expected_imports) <= 2_000, _CODE + "_IMPORTS")
    objects = {path.relative_to(imports).as_posix(): path for path in imports.rglob("*.olean")}
    require(objects.keys() == expected_imports.keys(), _CODE + "_IMPORTS")
    require({name for _, name in socket.if_nameindex()} == {"lo"}, _CODE + "_NETWORK")

    def authorize(active_execution, active_procedure, release):
        require(active_execution == execution
                and raw_digest(active_procedure) == cohort["procedure_sha256"]
                and release == {"campaign": publication.marker["campaign"],
                                "statistics_sha256": roles["statistics"]["sha256"]},
                _CODE + "_PREFLIGHT")
        installation.proof_environment.verify()
        require(installation.compiler_digest == cohort["compiler_sha256"], _CODE + "_COMPILER")
        for name, path in objects.items():
            require(original._pin(expected_imports[name])
                    and raw_digest(path.read_bytes()) == expected_imports[name], _CODE + "_IMPORTS", name)
        return True

    documents, witness, campaign = original.prepare_campaign(publication, execution, authorize)
    with TemporaryDirectory(prefix="geolean-refined-confirmation-") as directory:
        folder = Path(directory)
        for name, raw in documents.items():
            (folder / f"{name}.json").write_bytes(raw)
        command = installation.proof_command("--run", str(observer), str(folder), *witness)
        completed = subprocess.run(command, cwd=cohort_dir, env=installation.environment(local_imports=(imports,)),
                                   check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    installation.proof_environment.verify()
    result = decode(completed.stdout)
    require(type(result) is dict and result.get("status") == "REFINED_WITNESSED_COVERAGE_REPLAYED"
            and result.get("words") == campaign["witness"]["confirmation_slots"]
            and result.get("failed") == campaign["witness"]["unavailable_slots"]
            and result.get("witness_sequence") == campaign["witness_position"]
            and result["hits"] + result["misses"] + result["failed"] == result["words"]
            and result.get("conditional_joint_coverage_lower") == "19/20", _CODE + "_RESULT")
    return {
        "format": "geolean-refined-witnessed-coverage-replay/1",
        "publication_sha256": publication_sha256,
        "request_sha256": request_sha256,
        "cohort_sha256": cohort_sha256,
        "native_preflight_sha256": roles["native_preflight"]["sha256"],
        "procedure_sha256": roles["procedure"]["sha256"],
        "replayed_documents_sha256": {role: raw_digest(raw) for role, raw in documents.items()},
        "proof": proof,
        "campaign": campaign,
        "observation": result,
        "scientific_qualification_established": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--cohort", type=Path, required=True)
    parser.add_argument("--cohort-sha256", required=True)
    parser.add_argument("--bundle", type=Path, required=True)
    args = parser.parse_args()
    try:
        receipt = replay(args.publication, args.publication_sha256, args.request_sha256,
                         args.cohort, args.cohort_sha256, args.bundle)
    except subprocess.CalledProcessError as error:
        parser.exit(1, error.stderr.decode(errors="replace"))
    except (VerificationError, OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"{error}\n")
    print(canonical(receipt).decode())


if __name__ == "__main__":
    main()
