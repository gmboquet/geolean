#!/usr/bin/env python3
"""Compare two pinned antecedent ground-return surveys on one nominal UTM patch."""

import argparse
import hashlib
import json
import os
from fractions import Fraction
from math import ceil, floor
from pathlib import Path
import subprocess

import laspy
from laspy.copc import Bounds
from laspy.vlrs.known import WktCoordinateSystemVlr
import numpy as np

from prepare_river_r03_antecedent_coverage import thresholds


_GRID = "us_noaa_nadcon5_nad83_2007_nad83_2011_conus.tif"
_GRID_PIN = "560d65e871afdcfed3d736074f5b3b82cb2fd74d25f988cc556824eceeafce96"
_FRAME_2009 = "NAD83(NSRS2007) / UTM zone 10N"
_FRAME_2013 = "NAD83(2011) / UTM zone 10N"


def _transform(cct, grid, xy, *, inverse=False):
    command = [str(cct), "-d", "9", "-z", "0", "-t", "0"]
    if inverse:
        command.append("-I")
    command.extend(("+proj=pipeline", "+step", "+inv", "+proj=utm", "+zone=10", "+ellps=GRS80",
                    "+step", "+proj=gridshift", "+no_z_transform", "+grids=" + str(grid.resolve()),
                    "+step", "+proj=utm", "+zone=10", "+ellps=GRS80"))
    coordinates = "".join(f"{float(x):.12f} {float(y):.12f}\n" for x, y in xy)
    result = subprocess.run(command, input=coordinates, text=True, capture_output=True, check=True,
                            env={**os.environ, "PROJ_NETWORK": "OFF"})
    rows = [line.split() for line in result.stdout.splitlines()]
    if len(rows) != len(xy):
        raise ValueError("the datum transform did not return one row per input point")
    mapped = np.array([[float(row[0]), float(row[1])] for row in rows])
    if not np.isfinite(mapped).all():
        raise ValueError("the datum transform produced invalid coordinates")
    return mapped


def measure(path, pin, bounds, frame, *, cct=None, grid=None):
    west, south, east, north = bounds
    native = np.array([(west, south), (west, north), (east, south), (east, north)])
    if grid is not None:
        native = _transform(cct, grid, native, inverse=True)
    # Query a padded box and apply the common half-open patch to the decoded points.
    with path.open("rb") as raw:
        size = os.fstat(raw.fileno()).st_size
        if hashlib.file_digest(raw, "sha256").hexdigest() != pin:
            raise ValueError(f"unexpected original digest for {path.name}")
        raw.seek(0)
        with laspy.CopcReader(raw, close_fd=False) as survey:
            wkt = [record.string for record in survey.header.vlrs if isinstance(record, WktCoordinateSystemVlr)]
            if len(wkt) != 1 or not wkt[0].startswith(f'COMPD_CS["{frame} + NAVD88 height"'):
                raise ValueError(f"unexpected horizontal or vertical reference for {path.name}")
            points = survey.query(Bounds(native.min(axis=0) - 2, native.max(axis=0) + 2))
            ground = (np.asarray(points.classification) == 2) & ~np.asarray(points.withheld, dtype=bool)
            ground &= ~np.asarray(points.synthetic, dtype=bool)
            if not ground.any():
                raise ValueError(f"no eligible ground returns near the selected patch for {path.name}")
            if grid is None:
                x0, x1 = thresholds(west, east, east - west, survey.header.scales[0], survey.header.offsets[0])
                y0, y1 = thresholds(south, north, north - south, survey.header.scales[1], survey.header.offsets[1])
                x, y = points.X[ground], points.Y[ground]
                in_patch = (x0 <= x) & (x < x1) & (y0 <= y) & (y < y1)
            else:
                xy = np.column_stack((np.asarray(points.x)[ground], np.asarray(points.y)[ground]))
                xy = _transform(cct, grid, xy)
                x, y = xy.T
                in_patch = (west <= x) & (x < east) & (south <= y) & (y < north)
            z = points.Z[ground][in_patch]
            if len(z) == 0:
                raise ValueError(f"no eligible ground returns in the selected patch for {path.name}")
            scale, origin = Fraction(float(survey.header.scales[2])), Fraction(float(survey.header.offsets[2]))
            if scale <= 0:
                raise ValueError(f"unexpected vertical scale for {path.name}")
            ordered = sorted(map(int, z))
            middle = (len(ordered) - 1) // 2
            middle_z = Fraction(ordered[middle] + ordered[-middle - 1], 2)
            return {
                "original_sha256": "sha256:" + pin, "bytes": size, "native_horizontal_reference": frame,
                "count": len(ordered),
                "navd88_elevation_mm": [floor(1000 * (origin + scale * ordered[0])),
                                        ceil(1000 * (origin + scale * ordered[-1]))],
                "median_navd88_elevation_mm": str(round(1000 * (origin + scale * middle_z), 3)),
                "wkt_sha256": "sha256:" + hashlib.sha256(wkt[0].encode()).hexdigest(),
            }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tile-2009", required=True, type=Path)
    parser.add_argument("--sha256-2009", required=True)
    parser.add_argument("--tile-2013", required=True, type=Path)
    parser.add_argument("--sha256-2013", required=True)
    parser.add_argument("--grid", required=True, type=Path)
    parser.add_argument("--cct", required=True, type=Path)
    parser.add_argument("--bounds", nargs=4, required=True, type=int, metavar=("W", "S", "E", "N"))
    args = parser.parse_args()
    west, south, east, north = args.bounds
    if not 0 < east - west <= 100 or not 0 < north - south <= 100:
        parser.error("select a patch no larger than 100 metres on each axis")
    with args.grid.open("rb") as grid:
        if args.grid.name != _GRID or hashlib.file_digest(grid, "sha256").hexdigest() != _GRID_PIN:
            parser.error("select the pinned NADCON5 NSRS2007-to-2011 grid")
    early = measure(args.tile_2009, args.sha256_2009, args.bounds, _FRAME_2009, cct=args.cct, grid=args.grid)
    late = measure(args.tile_2013, args.sha256_2013, args.bounds, _FRAME_2013)
    early_lower, early_upper = early["navd88_elevation_mm"]
    late_lower, late_upper = late["navd88_elevation_mm"]
    print(json.dumps({
        "format": "geolean-river-r03-nominal-repeat-ground/1",
        "patch_epsg_6339_west_south_east_north_m": args.bounds,
        "nadcon5_grid_sha256": "sha256:" + _GRID_PIN,
        "survey_2009": early, "survey_2013": late,
        "differences_2013_minus_2009_navd88_mm": [late_lower - early_upper, late_upper - early_lower],
        "scope": "Observed ground-return ranges at nominally projected positions. Surface stability and pointwise registration error require independent evidence.",
    }, indent=2))


if __name__ == "__main__":
    main()
