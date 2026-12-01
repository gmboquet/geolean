#!/usr/bin/env python3
"""Prepare fit-only Lake Ohrid requests and observe the original checkpoint."""

import argparse
from datetime import datetime, timezone
from decimal import Decimal
from hashlib import file_digest, sha256
from inspect import signature
import json
from pathlib import Path
import platform
from struct import pack
import sys

from check_onestrata_ohrid_source_selection import SELECTION, census_depths, read_original, require


CHECKPOINT_SELECTION = SELECTION.with_name("checkpoint-selection.json")
FIT_CONTROLS = SELECTION.with_name("fit-control-observations.json")
MASK = "[MASK]"


def digest(path):
    with path.open("rb") as stream:
        return "sha256:" + file_digest(stream, "sha256").hexdigest()


def write_json(path, value):
    payload = json.dumps(value, separators=(",", ":"), sort_keys=True, allow_nan=False)
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(payload + "\n")


def prepare(data_directory, output):
    selection = json.loads(SELECTION.read_bytes())
    original = read_original(data_directory, selection["originals"]["diatom_counts"])
    focal = selection["fossil_target"]
    census_depths(original, focal["focal_column"])
    controls = json.loads(FIT_CONTROLS.read_bytes())["controls"]
    require([(row["horizon"], row["depth"]) for row in controls] == [
        (row["horizon"], row["depth_mcd"]) for row in selection["fit_date_controls"]],
        "Changed fit control depths")
    shallow, deep = (Decimal(row["depth"]) for row in controls)
    targets = {role: Decimal(selection[role]["depth_mcd"]) for role in ("date_target", "fossil_target")}
    require(all(shallow < depth < deep for depth in targets.values()), "Fit controls do not bracket both masks")
    header, *rows = original.partition(b"*/")[2].strip().splitlines()
    columns = header.decode().split("\t")
    species = {
        focal["focal_token"]: columns.index(focal["focal_column"]),
        focal["second_exact_token"]: next(i for i, col in enumerate(columns)
                                           if col.startswith("U. capitata [#]")),
    }
    exposed = []
    for line in rows:
        depth_field, _, remaining = line.partition(b"\t")
        depth = Decimal(depth_field.decode())
        if depth in targets.values():
            continue
        cells = remaining.split(b"\t")
        require(len(cells) + 1 == len(columns), "Changed fit census width")
        counts = [int(value) for value in cells[1:]]
        require(all(value >= 0 for value in counts) and sum(counts) > 0, "Invalid fit census values")
        exposed.append({
            "depth_mcd": str(depth), "planktic_effort": sum(counts),
            "selected_counts": {token: int(cells[index - 1]) for token, index in species.items()},
        })
    occurrences = [(-Decimal(row["depth_mcd"]), token) for row in exposed
                   for token, count in row["selected_counts"].items() if count > 0]
    require(occurrences, "No admissible fit-only fossils in the selected support")
    requests = {}
    for role, depth in targets.items():
        ordered = sorted([*occurrences, (-depth, MASK)])
        requests[role] = {"fossils": [token for _, token in ordered],
                          "heights_m": [str(height) for height, _ in ordered]}
    output.mkdir()
    fit_path = output / "fit-only-census.json"
    write_json(fit_path, {"format": "geolean-onestrata-fit-census/1", "rows": exposed,
                          "context": "Full measured core, omitting both reserved depths before count decoding",
                          "positive_occurrences_inside_fit_date_bracket": sum(
                              shallow < -height < deep for height, _ in occurrences),
                          "source_sha256": "sha256:" + selection["originals"]["diatom_counts"]["sha256"]})
    write_json(output / "forecast-inputs.json", {
        "format": "geolean-onestrata-split-unwindowed-input/1", "requests": requests,
        "source_selection_sha256": digest(SELECTION), "fit_control_sha256": digest(FIT_CONTROLS),
        "fit_census_sha256": digest(fit_path), "checkpoint_selection_sha256": digest(CHECKPOINT_SELECTION),
    })


def capture(inputs, expected, source_root, checkpoint, metadata_path, output, retain_occurrence_words=False):
    started = datetime.now(timezone.utc).isoformat()
    input_pin = digest(inputs)
    require(input_pin == expected, "Changed sealed fit-only producer input")
    request = json.loads(inputs.read_bytes())
    require(request["format"] == "geolean-onestrata-split-unwindowed-input/1"
            and request["checkpoint_selection_sha256"] == digest(CHECKPOINT_SELECTION), "Changed producer selection")
    selection = json.loads(CHECKPOINT_SELECTION.read_bytes())
    checkpoint_files = {"pytorch_model.bin": "weight_sha256", "vocab.txt": "vocabulary_sha256",
                        "config.json": "config_sha256", "code_meta.json": "code_meta_sha256"}
    for name, key in checkpoint_files.items():
        require(digest(checkpoint / name) == selection[key], f"Changed checkpoint original: {name}")
    require(digest(metadata_path) == selection["metadata_original"]["sha256"], "Changed model metadata")
    require({path.name: digest(path) for path in (source_root / "src").glob("*.py")}
            == selection["source_file_sha256"], "Changed original OneStrata source roster")
    metadata = json.loads(metadata_path.read_bytes())["model"]
    config = json.loads((checkpoint / "config.json").read_bytes())
    code_meta = json.loads((checkpoint / "code_meta.json").read_bytes())
    release = metadata["release"]
    require(release["release_id"] == selection["release_id"] and metadata["mask_token"] == MASK
            and code_meta["git_commit"] == release["model"]["code_git_commit"] == selection["source_revision"]
            and all(code_meta[key] == config[key] == metadata[key] for key in ("arch_version", "model_impl")),
            "Changed original model identity")
    vocabulary = (checkpoint / "vocab.txt").read_text(encoding="utf-8").splitlines()
    tokens = selection["tokens"]
    require(len(vocabulary) == config["vocab_size"] and all(vocabulary[i] == token for token, i in tokens.items()),
            "Changed model token identity")

    sys.path.insert(0, str(source_root.resolve()))
    import torch
    from src.onestrata import OneStrata

    torch.set_num_threads(6)
    torch.use_deterministic_algorithms(True)
    parameters = signature(OneStrata.__init__).parameters
    model = OneStrata(**{key: value for key, value in config.items() if key in parameters}).eval()
    state = torch.load(checkpoint / "pytorch_model.bin", weights_only=True, map_location="cpu", mmap=True)
    model.load_state_dict(state, strict=True)
    loaded = model.state_dict()
    require(loaded.keys() == state.keys() and all(tensor.dtype == state[name].dtype and torch.equal(tensor, state[name])
            for name, tensor in loaded.items()), "Loaded state differs from the original saved tensors")

    targets = {}
    occurrence_words = {}
    require(set(request["requests"]) == {"date_target", "fossil_target"}, "Changed split request roster")
    fit_roster = None
    for role, part in sorted(request["requests"].items()):
        require(set(part) == {"fossils", "heights_m"}, "Unexpected external input operand")
        fossils, heights = part["fossils"], [Decimal(value) for value in part["heights_m"]]
        require(len(fossils) == len(heights) <= metadata["inference"]["max_len"] and fossils.count(MASK) == 1
                and heights == sorted(heights), "Unexpected single-mask occurrence and height roster")
        index = fossils.index(MASK)
        require(heights.count(heights[index]) == 1, "Fossil input on masked row")
        roster = [(token, height) for token, height in zip(fossils, heights, strict=True) if token != MASK]
        require(fit_roster is None or fit_roster == roster, "Fit occurrence input differs between the two masks")
        fit_roster = roster
        model_inputs = {
            "input_ids": torch.tensor([[tokens[token] for token in fossils]], dtype=torch.long),
            "attention_mask": torch.ones((1, len(fossils)), dtype=torch.bool),
            "height": torch.tensor([[float(height) for height in heights]], dtype=torch.float32),
            "compute_time": True, "return_logits": False,
        }
        with torch.inference_mode():
            rows = model(**model_inputs)["local_time_probs"][0].detach().cpu()
        require(rows.shape == (len(fossils), metadata["num_time_bins"]) and torch.isfinite(rows).all()
                and not (rows < 0).any() and torch.allclose(rows.to(torch.float64).sum(-1),
                    torch.ones(len(fossils), dtype=torch.float64), atol=1e-6, rtol=0),
                "Forward did not return normalized probabilities on the original grid")
        targets[role] = {
            "height_m": str(heights[index]), "height_word_as_decimal_m": repr(model_inputs["height"][0, index].item()),
            "mask_position_one_based": index + 1, "input_occurrences": len(fossils),
            "probability": [repr(value) for value in rows[index].tolist()],
        }
        if retain_occurrence_words:
            values = rows.flatten().tolist()
            occurrence_words[role] = pack(f"<{len(values)}f", *values)

    grid = model.time_centers.detach().cpu()
    require(grid.shape == (metadata["num_time_bins"],) and (grid[1:] > grid[:-1]).all(), "Invalid original age grid")
    output.mkdir()
    factor_artifacts = {}
    for role, words in occurrence_words.items():
        key = sha256(words).hexdigest()
        path = output / f"occurrences-{key}.f32le"
        if not path.exists():
            with path.open("xb") as stream:
                stream.write(words)
        factor_artifacts[role] = {"file": path.name, "sha256": digest(path), "bytes": len(words),
                                  "rows": targets[role]["input_occurrences"], "columns": grid.numel()}
    marginals = output / "unwindowed-checkpoint-marginals.json"
    write_json(marginals, {
        "format": "geolean-onestrata-r01-unwindowed-checkpoint-marginals/1", "input_sha256": input_pin,
        "grid_centers_ma": [repr(value) for value in grid.tolist()], "targets": targets,
    })
    observation = {
        "format": "geolean-onestrata-r01-local-forecast-observation/1", "input_sha256": input_pin,
        "marginals_sha256": digest(marginals), "checkpoint_selection_sha256": digest(CHECKPOINT_SELECTION),
        "launcher_sha256": digest(Path(__file__)), "loaded_state_members_checked": len(loaded),
        "python": platform.python_version(), "torch": torch.__version__, "machine": platform.machine(),
        "forward_arguments": sorted(model_inputs), "release": selection["release_id"],
        "started_at": started, "completed_at": datetime.now(timezone.utc).isoformat(),
        "checkpoint_training_exposure": "unverified", "execution": "local deterministic CPU checkpoint forward",
    }
    if retain_occurrence_words:
        observation["occurrence_factors"] = factor_artifacts
    write_json(output / "forecast-observation.json", observation)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    prep = commands.add_parser("prepare")
    for name in ("data_directory", "output"):
        prep.add_argument(name, type=Path)
    run = commands.add_parser("capture")
    run.add_argument("--expected-input-digest", required=True)
    run.add_argument("--retain-occurrence-words", action="store_true")
    for name in ("inputs", "source_root", "checkpoint", "metadata", "output"):
        run.add_argument(name, type=Path)
    args = parser.parse_args()
    if args.command == "prepare":
        prepare(args.data_directory, args.output)
    else:
        capture(args.inputs, args.expected_input_digest, args.source_root, args.checkpoint, args.metadata,
                args.output, args.retain_occurrence_words)


if __name__ == "__main__":
    main()
