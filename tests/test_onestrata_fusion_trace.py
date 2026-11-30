"""Exercise the original fusion trace preflight and exact input staging."""

from math import exp, log
from pathlib import Path
from struct import pack, unpack
from tempfile import TemporaryDirectory
from unittest import TestCase

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools.render_onestrata_fusion_trace import (
    CAPTURE, MANIFEST, PUBLICATION, REGISTRATION, TRACE, render, render_publication, select_materials,
)


def _packet(*, wrong_scale=False, wrong_product=False, wrong_output=False, wrong_axis=False, protected=None,
            nonlinear=False, log_shift=0.0, probability_shift=0.0, age_values=(100, 110)):
    originals = {}
    types = [1, 2, 2]
    axes = ["batch", "context_position", "age_bin"]

    def store(raw):
        pin = raw_digest(raw)
        originals[pin] = raw
        return pin

    def tensor(raw, dtype="float32", shape=types, directions=axes, pin=None):
        return {"format": "onestrata-tensor/1", "dtype": dtype, "shape": shape, "axes": directions,
                "bytes": len(raw), "sha256": store(raw) if pin is None else pin}

    checkpoint, config, runtime, export = map(raw_digest, (b"checkpoint", b"config", b"runtime", b"export"))
    registration = canonical({
        "format": REGISTRATION, "stage": "captured_forward", "checkpoint_sha256": checkpoint, "config_sha256": config,
        "runtime_registration_sha256": runtime, "shape": types, "global_dtype": "float32", "local_dtype": "float32",
        "output_dtype": "float32", "axis_dtype": "float32", "scale": "0.25" if wrong_scale else "0.5",
        "max_bytes": 144, "absolute_allowances": {
            "global_log": "0.000001", "fused_log_probability": "0.000001", "learned_probabilities": "0.000001",
        },
    })
    fused = pack("<4I", 0xBE45C860, 0xBF98B90C, 0xBF98B90C, 0xBE45C860)
    normalized = pack("<4f", -0.31, -1.31, -1.31, -0.31)
    probabilities = pack("<4f", 0.73, 0.27, 0.27, 0.73)
    if nonlinear:
        preferred, other, _, _ = unpack("<4f", fused)
        normalizer = log(1 + exp(other - preferred))
        first = -normalizer
        second = other - preferred - normalizer
        normalized = pack("<4f", first + log_shift, second, second, first)
        emitted = [exp(value) for value in unpack("<4f", normalized)]
        emitted[0] += probability_shift
        probabilities = pack("<4f", *emitted)
    outputs = {
        "global_probabilities": tensor(pack("<4I", *([0x3F000000] * 4))),
        "global_floor": tensor(pack("<4I", *([0x3F000000] * 4))),
        "global_log": tensor(pack("<4I", *([0xBF317218] * 4))),
        "local_logits": tensor(pack("<4I", 0x3F800000, 0xBF800000, 0xBF800000, 0x3F800000)),
        "scaled_local": tensor(pack("<4I", 0x3F400000 if wrong_product else 0x3F000000, 0xBF000000,
                                    0xBF000000, 0x3F000000), pin=protected),
        "fused_logits": tensor(fused),
        "fused_log_probability": tensor(normalized),
        "learned_probabilities": tensor(probabilities),
        "working_age_grid_ma": tensor(pack("<2f", *age_values), shape=[2],
                                      directions=["row" if wrong_axis else "age_bin"]),
        "fusion_scale": tensor(pack("<d", 0.5), "float64", [], []),
    }
    learned = raw_digest(b"unrelated captured output") if wrong_output else outputs["learned_probabilities"]["sha256"]
    capture = canonical({
        "format": CAPTURE, "fused_native_words_sha256": {"local_time_probs": learned},
        "fused_export_sha256": export, "checkpoint_sha256": checkpoint, "config_sha256": config,
        "probability_dtype": "torch.float32", "runtime": {"forward_exit": {"tensor_roles": {
            "local_time_probs": {"shape": types, "dtype": "torch.float32"},
        }}},
    })
    trace = canonical({
        "format": TRACE, "release_id": "development-fusion", "source_tree_sha256": raw_digest(b"tree"),
        "code_git_commit": "1" * 40, "entry_point": "single_context", "branch": "candidate",
        "originals": {
            name: {"sha256": pin, "bytes": size} for name, pin, size in (
                ("checkpoint", checkpoint, 10), ("config", config, 6), ("runtime_registration", runtime, 7),
                ("fusion_registration", raw_digest(registration), len(registration)),
                ("forward_capture", raw_digest(capture), len(capture)), ("fused_export", export, 6),
            )
        },
        "stages": {"captured_forward": {"decision": "observed", "inputs": {}, "outputs": outputs}},
    })
    return trace, registration, capture, originals


def _publication(directory, **packet_options):
    trace, registration, capture, materials = _packet(**packet_options)
    data = {"trace": trace, "registration": registration, "capture": capture}
    roots = {name: raw_digest(raw) for name, raw in data.items()}
    originals = {**materials, **{roots[role]: raw for role, raw in data.items()}}
    files = {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)} for pin, raw in originals.items()}
    stages = decode(trace)["stages"]["captured_forward"]["outputs"]
    publication = {
        "format": PUBLICATION, "status": "EXACT_OBSERVED_FIT_ORIGINALS_PREPARED", "fusion_status": "WITHIN",
        **{name + "_sha256": raw_digest(name.encode()) for name in
           ("provider_issue", "issue", "observer_attestation", "trust_snapshot", "checker", "fusion_receipt")},
        "roles": {role: files[digest] for role, digest in roots.items()},
        "tensor_members": {role: row["sha256"] for role, row in stages.items()}, "files": files,
        "geolean_kernel_replay_established": False, "field_qualification_established": False,
    }
    (directory / "objects").mkdir()
    for pin, raw in originals.items():
        (directory / files[pin]["path"]).write_bytes(raw)
    path = directory / MANIFEST
    path.write_bytes(canonical(publication))
    return path, publication, (trace, registration, capture, materials)


class FusionTraceTest(TestCase):
    def test_selected_originals_reach_generated_word_check(self):
        trace, registration, capture, originals = _packet()
        selection, material = select_materials(trace, registration, capture, read=lambda pin, _: originals[pin])
        self.assertEqual(len(material), 10)
        self.assertEqual(selection[-1], material["learned_probabilities"][0])
        source = render(trace, registration, capture, read=lambda pin, _: originals[pin])
        self.assertIn(b"replayTrace selection chosenRegistrationValue chosenTraceValue selectedWords = some ()", source)

    def test_scope_and_protected_roles_refuse_before_any_tensor_read(self):
        denied = raw_digest(b"protected dating original")
        for controls, error, restricted in (
            ({"wrong_axis": True}, "_TENSOR", ()),
            ({"wrong_output": True}, "_OBSERVED_OUTPUT", ()),
            ({"protected": denied}, "_TENSOR", (denied,)),
        ):
            with self.subTest(controls=controls), self.assertRaisesRegex(VerificationError, error):
                trace, registration, capture, _ = _packet(**controls)
                select_materials(trace, registration, capture, blocked=frozenset(restricted),
                                 read=lambda pin, _: self.fail(f"unexpected tensor read: {pin}"))


    def test_publication_stages_same_bytes_and_rejects_an_extra_role(self):
        with TemporaryDirectory(prefix="fusion-originals-") as temporary:
            path, publication, (trace, registration, capture, materials) = _publication(Path(temporary).resolve())
            prepared = render_publication(path, raw_digest(path.read_bytes()))
            self.assertEqual(prepared, render(trace, registration, capture, read=lambda pin, _: materials[pin]))
            foreign = raw_digest(b"an unrelated original")
            publication["files"][foreign] = {"path": "objects/" + foreign[7:], "sha256": foreign, "bytes": 21}
            path.write_bytes(canonical(publication))
            with self.assertRaisesRegex(VerificationError, "_CLOSURE"):
                render_publication(path, raw_digest(path.read_bytes()))

    def test_publication_nonlinear_check_uses_the_same_selected_originals(self):
        with TemporaryDirectory(prefix="fusion-originals-") as temporary:
            path, _, (trace, registration, capture, materials) = _publication(Path(temporary).resolve(), nonlinear=True)
            prepared = render_publication(path, raw_digest(path.read_bytes()), nonlinear=True)
            self.assertEqual(prepared, render(trace, registration, capture, nonlinear=True,
                                              read=lambda pin, _: materials[pin]))
            self.assertIn(b"theorem registeredFusionProbabilities", prepared)
            self.assertIn(b"OriginalFusionNonlinear.replay selection", prepared)
            self.assertIn(b"#print axioms GeoLean.OneStrata.R01.OriginalFusionNonlinear.replayTrace_of_replay", prepared)
