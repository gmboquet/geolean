#!/usr/bin/env python3
"""Read a bounded ground-return patch from pinned Clay Banks antecedent tiles."""

import argparse
import hashlib
import json
from fractions import Fraction
from math import ceil, floor
from os import fstat
from pathlib import Path

import laspy
import numpy as np
from laspy.copc import Bounds

from prepare_river_r03_antecedent_coverage import thresholds


def measure_tile(path, pin, west, south, east, north):
    with path.open("rb") as raw:
        if fstat(raw.fileno()).st_size != pin["original_bytes"]:
            raise ValueError(f"unexpected original size for {path.name}")
        if "sha256:" + hashlib.file_digest(raw, "sha256").hexdigest() != pin["original_sha256"]:
            raise ValueError(f"unexpected original digest for {path.name}")
        raw.seek(0)
        with laspy.CopcReader(raw, close_fd=False) as tile:
            # Query padded nodes, then enforce the exact half-open support in raw LAS integers.
            points = tile.query(Bounds(np.array([west - 1, south - 1]), np.array([east + 1, north + 1])))
            x0, x1 = thresholds(west, east, east - west, tile.header.scales[0], tile.header.offsets[0])
            y0, y1 = thresholds(south, north, north - south, tile.header.scales[1], tile.header.offsets[1])
            eligible = (x0 <= points.X) & (points.X < x1) & (y0 <= points.Y) & (points.Y < y1)
            eligible &= ~(np.asarray(points.withheld, dtype=bool) | np.asarray(points.synthetic, dtype=bool))
            z = points.Z[eligible & (np.asarray(points.classification) == 2)]
            if not len(z):
                return {"count": 0, "navd88_elevation_mm": None}

            spacing = Fraction(float(tile.header.scales[2]))
            origin = Fraction(float(tile.header.offsets[2]))
            if spacing <= 0:
                raise ValueError(f"nonpositive vertical scale for {path.name}")
            lower = floor(1000 * (origin + spacing * int(z.min())))
            upper = ceil(1000 * (origin + spacing * int(z.max())))
            return {"count": len(z), "navd88_elevation_mm": [lower, upper]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--bounds", type=int, nargs=4, required=True, metavar=("W", "S", "E", "N"))
    args = parser.parse_args()
    manifest = args.manifest.read_bytes()
    lidar = json.loads(manifest)["lidar"]
    if (lidar["horizontal_crs"], lidar["vertical_crs"], lidar["units"]) != ("EPSG:6339", "EPSG:5703", "m"):
        parser.error("the source must use the selected UTM and NAVD88 datums in metres")
    west, south, east, north = args.bounds
    w, s, e, n = lidar["screening_rectangle_m"]
    if not (w <= west < east <= e and s <= south < north <= n):
        parser.error("the patch must be within the selected antecedent screening rectangle")
    results = {
        name: measure_tile(args.directory / name, pin, west, south, east, north)
        for name, pin in sorted(lidar["tiles"].items())
    }
    print(json.dumps({
        "source_handoff_sha256": "sha256:" + hashlib.sha256(manifest).hexdigest(),
        "bounds_m_west_south_east_north": args.bounds,
        "by_tile": results,
    }, indent=2))


if __name__ == "__main__":
    main()
