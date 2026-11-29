"""Read and stage an exact content-addressed Oil proof publication."""

import argparse
from contextlib import ExitStack, contextmanager
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError, require
from tools.prepare_scicert_oil_r02_publication import _object_path, _read_file


@contextmanager
def _package(path, pins, *, name, read_manifest, limit, diagnostic):
    require(path.name == name, diagnostic + "_PATH")
    roster = {}
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
    with ExitStack() as descriptors:
        def opened(name, parent=None):
            fd = os.open(name, flags, dir_fd=parent)
            descriptors.callback(os.close, fd)
            return fd

        package = opened(path.parent)
        raw = _read_file(package, name, limit)
        manifest = read_manifest(raw, *pins)
        store = opened("store", package)
        attachments = opened("attachment", store)
        for entry in manifest["roles"].values():
            pin = entry["sha256"]
            roster.setdefault(pin[7:9], set()).add(pin[9:])
        shards = {prefix: opened(prefix, attachments) for prefix in roster}

        def verify_inventory():
            require(set(os.listdir(package)) == {name, "store"} and set(os.listdir(store)) == {"attachment"}
                    and set(os.listdir(attachments)) == set(shards)
                    and all(set(os.listdir(fd)) == roster[prefix] for prefix, fd in shards.items()),
                    diagnostic + "_INVENTORY")

        verify_inventory()
        yield raw, lambda pin, size: _read_file(shards[pin[7:9]], pin[9:], size)
        verify_inventory()


def stage_cli(argv, *, description, manifest_name, read_manifest, prepare, proof_name, limits, diagnostic):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    names = ("publication", "request", "candidate", "selection")
    for role in names:
        parser.add_argument(f"--{role}-sha256", required=True)
    args = parser.parse_args(argv)
    pins = {name: getattr(args, f"{name}_sha256") for name in names}
    try:
        with _package(args.publication, tuple(pins.values()), name=manifest_name,
                      read_manifest=read_manifest, limit=limits.bytes, diagnostic=diagnostic) as (raw, original):
            report, source, originals = prepare(raw, original=original, **{"expected_" + k: v for k, v in pins.items()})
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), diagnostic + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        stem = manifest_name.removesuffix("-originals.json")
        with TemporaryDirectory(prefix=f".geolean-{stem}-", dir=output.parent) as scratch:
            stage = Path(scratch) / "prepared"
            stage.mkdir()
            for pin, payload in originals.items():
                destination = stage / _object_path(pin)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(payload)
            (stage / manifest_name).write_bytes(raw)
            (stage / proof_name).write_bytes(source)
            prepared = canonical(report, limits)
            (stage / "preparation.json").write_bytes(prepared)
            require(not output.exists() and not output.is_symlink(), diagnostic + "_OUTPUT")
            stage.rename(output)
        print(raw_digest(prepared))
    except (OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0
