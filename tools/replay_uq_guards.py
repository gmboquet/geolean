#!/usr/bin/env python3
"""Replay the retained UQ authority controls in a selected proof environment."""

import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core import uq_guarded_native as native  # noqa: E402
from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.codec import canonical, decode, raw_digest  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402

_FORWARD = "forward/v2"
_POSTERIOR = "continuous-posterior/v2"
_ROBUST = "robust-global-dual/v2"


def _documents(name, definitions):
    fixture = ROOT / "tests/lean/accept" / name
    literals = dict(re.findall(r'^private def (\w+) := (?:bytes )?r#"([^\r\n]*)"#$', fixture.read_text(), re.M))
    return {role: literals[key].encode("ascii")
            for role, key in zip(native.ORIGINAL_ROLES, definitions, strict=True)}


def _rebind(originals, source, evidence=None):
    request = decode(originals["request"])
    source_bytes = canonical(source)
    request["source"] = raw_digest(source_bytes)
    changed = {**originals, "source": source_bytes, "request": canonical(request)}
    if evidence is not None:
        changed["evidence"] = evidence
    return changed


def cases():
    forward = _documents("ForwardExecution.lean", ("sourceText", "requestText", "lawBytes", "pushBytes"))
    fixture = ROOT / "tests/fixtures/continuous_uq"
    posterior = {
        "source": (fixture / "posterior-source.json").read_bytes(),
        "request": (fixture / "posterior-request.json").read_bytes(),
        "law": (fixture / "input-law.json").read_bytes(),
        "evidence": (fixture / "likelihood.json").read_bytes(),
    }
    robust = _documents("ContinuousUQ.lean", ("robustSource", "robustRequest", "robustLaw", "dual"))

    diagnostics = decode(posterior["source"])
    diagnostics["profile"]["sampler_diagnostics"] = {"ess": 2_000_000_000, "claimed_coverage": "1/1"}
    optimistic = _rebind(posterior, diagnostics)
    sample = decode(posterior["evidence"])
    sample["kind"] = "approximate-posterior-sample/v1"
    sample_bytes = canonical(sample)
    diagnostics["profile"]["likelihood_digest"] = raw_digest(sample_bytes)

    local = decode(robust["source"])
    local["profile"]["scope"] = "local"
    fit = decode(robust["source"])
    # The original surrogate radius is zero. The asserted end-to-end radius
    # is unchanged, so the unresolved channel itself distinguishes this case.
    assert fit["channels"]["surrogate"]["bound"] == "0/1"
    fit["channels"]["surrogate"] = {"bound": None, "basis": "unverified-fit"}

    changed_law = decode(forward["source"])
    changed_law["law"]["model_premises"] = ["different-input-law"]
    coverage = decode(forward["source"])
    coverage["profile"]["kind"] = "coverage"

    return (
        ("forward-enclosure", _FORWARD, forward, False),
        ("conditional-posterior", _POSTERIOR, posterior, False),
        ("global-dual", _ROBUST, robust, False),
        ("optimistic-diagnostics", _POSTERIOR, optimistic, False),
        ("sample-only", _POSTERIOR, _rebind(posterior, diagnostics, sample_bytes), True),
        ("local-optimum", _ROBUST, _rebind(robust, local), True),
        ("unresolved-fit", _ROBUST, _rebind(robust, fit), True),
        ("changed-model-premises", _FORWARD, _rebind(forward, changed_law), True),
        ("coverage-overclaim", _FORWARD, _rebind(forward, coverage), True),
        ("wrong-request-profile", _FORWARD, posterior, True),
    )


def partitioned_cases():
    fixture = ROOT / "tests/fixtures/partitioned_dual"
    candidate = (fixture / "original/candidate.json").read_bytes()
    base = {
        role: (fixture / "attained" / f"{role}.json").read_bytes() for role in native.PARTITIONED_ROLES
    }

    def selected(directory):
        return {
            role: (directory / f"{role}.json").read_bytes() if (directory / f"{role}.json").is_file() else raw
            for role, raw in base.items()
        }

    controls = (
        ("retargeted-report", "scopeMismatch"),
        ("finite-table-in-place-of-law", "lawRejected"),
        ("interior-dual-violation", "invalidDual"),
        ("wrong-seam-cell", "invalidWitness"),
        ("excess-expanded-bound", "ceilingExceeded"),
    )
    return (
        ("partitioned-attained", native.PARTITIONED_PROFILE, base, None, candidate),
        ("partitioned-positive-gap", native.PARTITIONED_PROFILE, selected(fixture / "feasible"), None, candidate),
        *((name, native.PARTITIONED_PROFILE, selected(fixture / "controls" / name), failure, candidate)
          for name, failure in controls),
        ("foreign-candidate", native.PARTITIONED_PROFILE, base, "originalMismatch", candidate + b" "),
    )


def replay(bundle, expected, destination, seconds, *, partitioned=False):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    installation = LeanInstallation(
        bundle / "data/toolchain/bin/lean", bundle / "data/project/.lake/packages",
        environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
        expected_environment=expected, timeout=seconds, measure_compiler=True,
    )
    budget = Budget(Limits(seconds=seconds))
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-uq-guards-", dir=destination.parent) as folder:
        output = Path(folder) / "replay"
        output.mkdir()
        observed = {}
        selected_cases = partitioned_cases() if partitioned else ((*case, None) for case in cases())
        with installation.session(budget):
            for name, profile, originals, refusal, candidate in selected_cases:
                case = output / name
                case.mkdir()
                for role, raw in originals.items():
                    (case / f"{role}.json").write_bytes(raw)
                requested = raw_digest(originals["request"])
                if candidate is None:
                    method = native.prove_refusal if refusal else native.replay
                    record = method(profile, originals, requested, installation, case / "Proof.lean", budget=budget)
                else:
                    (case / "candidate.json").write_bytes(candidate)
                    pin = {"sha256": raw_digest(candidate), "bytes": len(candidate)}
                    if refusal is None:
                        record = native.replay_partitioned(originals, requested, pin,
                                                           installation, case / "Proof.lean", budget=budget)
                    else:
                        record = native.prove_partitioned_refusal(originals, requested, pin, refusal,
                                                                  installation, case / "Proof.lean", budget=budget)
                evidence = record.pop("kernel_evidence")
                (case / "kernel.json").write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n")
                observed[name] = {**record, **{key: evidence[key] for key in (
                    "proof_source_sha256", "proof_object_sha256", "input_audits", "owned_library",
                )}}
                print(f"{name}: {record['outcome']}", flush=True)
        report = {
            "format": ("geolean-local-partitioned-uq-guard-controls/1" if partitioned
                       else "geolean-local-uq-guard-controls/1"),
            "task": "GL-W45-A03",
            "environment_sha256": installation.proof_environment.identity,
            "compiler": installation.version,
            "compiler_sha256": installation.compiler_digest,
            "method_audits": evidence["method_audits"],
            "method_sources": evidence["method_sources"],
            "cases": observed,
            "scicert_candidate_binding_established": False,
            "independent_host_approval": False,
        }
        if not partitioned:
            unchanged = observed["optimistic-diagnostics"]["scope"] == observed["conditional-posterior"]["scope"]
            if not unchanged:
                raise ValueError("Sampler diagnostics changed the checked premise scope")
            report["optimistic_diagnostics_scope_unchanged"] = unchanged
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise RuntimeError("Replay destination appeared concurrently")
        output.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--expected", required=True, help="Independently selected bundle manifest digest")
    parser.add_argument("--destination", type=Path, required=True, help="New directory for original bytes and proof evidence")
    parser.add_argument("--seconds", type=int, default=600)
    parser.add_argument("--partitioned", action="store_true", help="Replay the partitioned continuous dual profile")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    replay(args.bundle, args.expected, args.destination.absolute(), args.seconds, partitioned=args.partitioned)


if __name__ == "__main__":
    main()
