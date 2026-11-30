#!/usr/bin/env python3
"""Prepare a scoped Reservoir R01 original-input binding for proof review."""

import argparse
from contextlib import ExitStack
import os
from pathlib import Path
import stat

from geolean.core.codec import canonical
from geolean.core.errors import VerificationError, require
from geolean.core.reservoir_r01_request import bind, _LIMITS, _SELECTION_MAX


def _read(directory, relative, maximum):
    """Open a pinned, non-aliased path through the host-selected directory."""
    flags = os.O_RDONLY | os.O_NOFOLLOW
    code = "RESERVOIR_R01_REQUEST_FILE"
    *parents, name = Path(relative).parts
    with ExitStack() as opened:
        parent = directory
        for part in parents:
            parent = os.open(part, flags | os.O_DIRECTORY, dir_fd=parent)
            opened.callback(os.close, parent)
        stream = opened.enter_context(os.fdopen(os.open(name, flags | os.O_NONBLOCK, dir_fd=parent), "rb"))
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and 0 < before.st_size <= maximum, code, relative)
        raw = stream.read(before.st_size + 1)
        after = os.stat(name, dir_fd=parent, follow_symlinks=False)
        identities = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size", "st_mtime_ns", "st_ctime_ns")
        require(len(raw) == before.st_size and all(getattr(before, key) == getattr(after, key) for key in identities),
                code, relative)
        return raw


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("selection", "review", "checker-source"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("selection-sha256", "review-sha256", "proof-request-sha256", "trust-sha256", "source-digest",
                 "build-digest", "registry-digest"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--unavailable", action="append", default=[])
    args = parser.parse_args(argv)

    try:
        with ExitStack() as opened:
            def selected(path):
                fd = os.open(path.parent, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
                opened.callback(os.close, fd)
                return fd

            root = selected(args.selection)
            record = bind(_read(root, args.selection.name, _SELECTION_MAX),
                          _read(selected(args.review), args.review.name, _LIMITS.bytes),
                          selection_sha256=args.selection_sha256, review_sha256=args.review_sha256,
                          proof_request_sha256=args.proof_request_sha256, trust_sha256=args.trust_sha256,
                          candidate={name: getattr(args, name) for name in ("source_digest", "build_digest", "registry_digest")},
                          checker_source=_read(selected(args.checker_source), args.checker_source.name, _SELECTION_MAX),
                          read_original=lambda ref, limit: _read(root, ref["path"], limit),
                          unavailable=frozenset(args.unavailable))
        print(canonical(record, _LIMITS).decode("ascii"))
    except (VerificationError, OSError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
