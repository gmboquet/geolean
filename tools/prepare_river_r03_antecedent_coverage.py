#!/usr/bin/env python3
"""Reduce the pinned Clay Banks antecedent COPC tiles to a ground-return bitmap."""

import argparse
import hashlib
import json
from fractions import Fraction
from importlib.metadata import version
from math import ceil
from os import fstat
from pathlib import Path

import laspy
import numpy as np


CHUNK_POINTS = 500_000


def thresholds(lower, upper, cell_metres, scale, offset):
    """Find the first integer LAS coordinate at or beyond each cell edge."""
    spacing = Fraction(float(scale))
    origin = Fraction(float(offset))
    if spacing <= 0:
        raise ValueError("LAS coordinate scale must be positive")
    return np.array(
        [ceil((edge - origin) / spacing) for edge in range(lower, upper + 1, cell_metres)],
        dtype=np.int64,
    )


def accumulate_tile(path, pin, bounds, cell_metres, returns, ground):
    west, south, east, north = bounds
    rows, columns = returns.shape
    point_count = selected_count = ground_count = 0
    with path.open("rb") as original:
        if fstat(original.fileno()).st_size != pin["original_bytes"]:
            raise ValueError(f"unexpected original size for {path.name}")
        sha256 = hashlib.file_digest(original, "sha256").hexdigest()
        if "sha256:" + sha256 != pin["original_sha256"]:
            raise ValueError(f"unexpected original bytes for {path.name}")
        original.seek(0)
        with laspy.open(original, closefd=False, laz_backend=laspy.LazBackend.Lazrs) as tile:
            x_edges = thresholds(west, east, cell_metres, tile.header.scales[0], tile.header.offsets[0])
            y_edges = thresholds(south, north, cell_metres, tile.header.scales[1], tile.header.offsets[1])
            for points in tile.chunk_iterator(CHUNK_POINTS):
                point_count += len(points)
                x = np.searchsorted(x_edges, points.X, side="right") - 1
                y = np.searchsorted(y_edges, points.Y, side="right") - 1
                eligible = (0 <= x) & (x < columns) & (0 <= y) & (y < rows)
                eligible &= ~(np.asarray(points.withheld, dtype=bool) |
                              np.asarray(points.synthetic, dtype=bool))
                cell = y[eligible] * columns + x[eligible]
                class_two = np.asarray(points.classification)[eligible] == 2
                returns += np.bincount(cell, minlength=rows * columns).reshape(returns.shape)
                ground += np.bincount(cell[class_two], minlength=rows * columns).reshape(ground.shape)
                selected_count += int(eligible.sum())
                ground_count += int(class_two.sum())
            if point_count != tile.header.point_count or point_count != pin["point_count"]:
                raise ValueError(f"short point stream for {path.name}")
    return {
        "original_sha256": pin["original_sha256"],
        "original_bytes": pin["original_bytes"],
        "decoded_points": point_count,
        "eligible_points_in_grid": selected_count,
        "ground_points_in_grid": ground_count,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True, help="SciCert antecedent lidar handoff")
    parser.add_argument("--directory", type=Path, required=True, help="directory of full NOAA COPC files")
    parser.add_argument("--cell-metres", type=int, required=True, help="integer grid cell width in metres")
    parser.add_argument("--bitmap", type=Path, required=True, help="output ASCII bitmap")
    arguments = parser.parse_args()

    original_manifest = arguments.manifest.read_bytes()
    lidar = json.loads(original_manifest)["lidar"]
    bounds = lidar["screening_rectangle_m"]
    west, south, east, north = bounds
    cell_metres = arguments.cell_metres
    if lidar["horizontal_crs"] != "EPSG:6339" or lidar["units"] != "m":
        parser.error("the screening rectangle must use native EPSG:6339 metres")
    width, height = east - west, north - south
    if cell_metres <= 0 or width <= 0 or height <= 0 or width % cell_metres or height % cell_metres:
        parser.error("the screening rectangle must tile exactly into the requested cells")
    shape = (height // cell_metres, width // cell_metres)
    returns = np.zeros(shape, dtype=np.int64)
    ground = np.zeros_like(returns)
    tiles = {
        name: accumulate_tile(arguments.directory / name, pin, bounds, cell_metres, returns, ground)
        for name, pin in sorted(lidar["tiles"].items())
    }
    if not tiles:
        parser.error("the antecedent roster must include at least one tile")

    marks = np.where(ground > 0, "g", np.where(returns > 0, "r", "."))
    bitmap = ("\n".join("".join(row) for row in marks) + "\n").encode("ascii")
    arguments.bitmap.write_bytes(bitmap)
    print(json.dumps({
        "source_handoff_sha256": "sha256:" + hashlib.sha256(original_manifest).hexdigest(),
        "source_crs": lidar["horizontal_crs"],
        "screening_rectangle_m_west_south_east_north": bounds,
        "cell_metres": cell_metres,
        "rows_south_to_north": shape[0],
        "columns_west_to_east": shape[1],
        "cells_with_no_eligible_return": int((returns == 0).sum()),
        "cells_with_only_non_ground_returns": int(((returns > 0) & (ground == 0)).sum()),
        "cells_with_ground_returns": int((ground > 0).sum()),
        "bitmap_sha256": "sha256:" + hashlib.sha256(bitmap).hexdigest(),
        "tiles": tiles,
        "decoder_versions": {name: version(name) for name in ("laspy", "lazrs", "numpy")},
    }, indent=2))


if __name__ == "__main__":
    main()
