"""Recompute the selected mixed-square goal-refinement witness with rational arithmetic."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial
from pathlib import Path


NUMERICAL_REPORT = "f00a2c5a56bdae4e8376e6975d8caa9cb38f8bf8cfbd77c84d9dd69fca041187"
POWERS = ((0, 0), (1, 0), (0, 1))


def moment(cell, x, y):
    lower = Fraction(factorial(x) * factorial(y), factorial(x + y + 2))
    return lower if cell == 0 else Fraction(1, (x + 1) * (y + 1)) - lower


def pairing(first, second):
    return sum(
        a * b * moment(cell, i + k, j + l)
        for cell, (first_cell, second_cell) in enumerate(zip(first, second, strict=True))
        for first_row, second_row in zip(first_cell, second_cell, strict=True)
        for (i, j), a in zip(POWERS, first_row, strict=True)
        for (k, l), b in zip(POWERS, second_row, strict=True)
    )


def subtract(first, second):
    return tuple(
        tuple(tuple(a - b for a, b in zip(left_row, right_row, strict=True))
              for left_row, right_row in zip(left, right, strict=True))
        for left, right in zip(first, second, strict=True)
    )


def scaled_bilinear_gradient(amplitude):
    cell = ((0, 0, amplitude), (0, amplitude, 0))
    return (cell, cell)


def selected_witness(source):
    if sha256(source).hexdigest() != NUMERICAL_REPORT:
        raise ValueError("Expected the original registered numerical report")
    packet = json.loads(source)["packet"]
    flux = tuple(
        ((Fraction(row["offset"][0]), Fraction(row["scale"]), 0),
         (Fraction(row["offset"][1]), 0, Fraction(row["scale"])))
        for row in packet["flux"]
    )
    weights = tuple(tuple((Fraction(value), 0, 0) for value in row) for row in packet["qoi"]["weights"])
    # The tangent (1, -1) has zero normal trace on the diagonal. Both
    # corrections are zero on the triangle incident to the Neumann sides.
    primal_correction = (((Fraction(-3, 4), 0, 0), (Fraction(3, 4), 0, 0)), ((0, 0, 0), (0, 0, 0)))
    dual_correction = (((Fraction(1, 2), 0, 0), (Fraction(-1, 2), 0, 0)), ((0, 0, 0), (0, 0, 0)))
    primal_trial = scaled_bilinear_gradient(Fraction(11, 16))
    adjoint_trial = scaled_bilinear_gradient(Fraction(1, 2))
    primal_defect = subtract(subtract(flux, primal_correction), primal_trial)
    adjoint_defect = subtract(subtract(weights, dual_correction), adjoint_trial)
    norm_primal = pairing(primal_defect, primal_defect)
    norm_adjoint = pairing(adjoint_defect, adjoint_defect)
    primal_radius = Fraction(22678689, 50000000)
    adjoint_radius = Fraction(45643547, 100000000)
    if not (norm_primal <= primal_radius**2 and norm_adjoint <= adjoint_radius**2):
        raise ValueError("A selected radius fails the exact squared-norm bound")
    center = (Fraction(packet["qoi"]["offset"]) + pairing(weights, primal_trial)
              + pairing(flux, adjoint_trial) - pairing(primal_trial, adjoint_trial))
    radius = primal_radius * adjoint_radius
    return {
        "center": str(center),
        "interval": [str(center - radius), str(center + radius)],
        "width": str(2 * radius),
        "norm_primal_squared": str(norm_primal),
        "norm_adjoint_squared": str(norm_adjoint),
        "primal_radius": str(primal_radius),
        "adjoint_radius": str(adjoint_radius),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original_numerical_report", type=Path)
    args = parser.parse_args()
    print(json.dumps(selected_witness(args.original_numerical_report.read_bytes()), indent=2, sort_keys=True))
