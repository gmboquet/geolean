"""Independent SI-unit plane-wave MT induction reference for small V&V signals.

Quasistatic Maxwell equations are curl(E) = -dB/dt and curl(H) = J,
with J = sigma E and B = mu H.  A measured 2x2 complex surface impedance
Z(f) is the boundary response of that conductivity problem.  Under the
plane-wave horizontal-field approximation E_hat(f) = Z(f) H_hat(f).

The code evaluates this response; it does not solve for Z from a subsurface
conductivity model.  Input B is tesla, Z is ohms, output E is volts/metre.
The discrete Fourier convention is forward exp(-2 pi i k n/N), inverse
exp(+2 pi i k n/N)/N. Negative-frequency responses are conjugate copies.
The O(N^2) transform makes this a transparent reference for short signals,
not a large-record production implementation.
"""

from __future__ import annotations

import cmath
import math
from collections.abc import Sequence

MU0_H_PER_M = 4e-7 * math.pi


def _finite_real(value: object, name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise TypeError(f"{name} must be a finite real number")
    result = float(value)
    if not math.isfinite(result):
        raise ValueError(f"{name} must be finite")
    return result


def _finite_complex(value: object, name: str) -> complex:
    if isinstance(value, bool) or not isinstance(value, (int, float, complex)):
        raise TypeError(f"{name} must be a finite complex number")
    result = complex(value)
    if not (math.isfinite(result.real) and math.isfinite(result.imag)):
        raise ValueError(f"{name} must be finite")
    return result


def _dft(samples: list[float]) -> list[complex]:
    size = len(samples)
    return [sum(samples[n] * cmath.exp(-2j * math.pi * k * n / size)
                for n in range(size)) for k in range(size)]


def _inverse_real(spectrum: list[complex]) -> list[float]:
    size = len(spectrum)
    signal = [sum(spectrum[k] * cmath.exp(2j * math.pi * k * n / size)
                  for k in range(size)) / size for n in range(size)]
    scale = max(1.0, *(abs(z.real) for z in signal))
    if any(abs(z.imag) > 1e-11 * scale for z in signal):
        raise ValueError("electric spectrum does not produce a real field")
    return [z.real for z in signal]


def apply_mt_impedance_si(
    b_north_tesla: Sequence[float],
    b_east_tesla: Sequence[float],
    sample_period_s: float,
    impedance_positive_ohm: Sequence[Sequence[Sequence[complex]]],
    *,
    permeability_h_per_m: float = MU0_H_PER_M,
) -> tuple[list[float], list[float]]:
    """Apply a measured MT response to equally spaced horizontal B samples.

    ``impedance_positive_ohm[k][component_e][component_h]`` is the 2x2
    impedance at frequency k/(N*sample_period_s), for k=0..floor(N/2).
    Frequencies beyond Nyquist are not accepted. DC and the even-N Nyquist
    matrices must be real so the reconstructed time series is real.
    """
    period = _finite_real(sample_period_s, "sample_period_s")
    mu = _finite_real(permeability_h_per_m, "permeability_h_per_m")
    if period <= 0 or mu <= 0:
        raise ValueError("sample period and permeability must be positive")
    north = [_finite_real(v, "b_north_tesla") for v in b_north_tesla]
    east = [_finite_real(v, "b_east_tesla") for v in b_east_tesla]
    size = len(north)
    if size < 2 or len(east) != size:
        raise ValueError("equal-length horizontal series with at least two samples required")
    if len(impedance_positive_ohm) != size // 2 + 1:
        raise ValueError("impedance must cover DC through Nyquist")
    matrices = []
    for k, matrix in enumerate(impedance_positive_ohm):
        if len(matrix) != 2 or any(len(row) != 2 for row in matrix):
            raise ValueError(f"impedance[{k}] must be 2x2")
        parsed = tuple(tuple(_finite_complex(v, f"impedance[{k}]") for v in row)
                       for row in matrix)
        if (k == 0 or size % 2 == 0 and k == size // 2) and any(
                abs(v.imag) > 1e-12 for row in parsed for v in row):
            raise ValueError("DC and Nyquist impedance must be real")
        matrices.append(parsed)
    bn = _dft(north)
    be = _dft(east)
    en = [0j] * size
    ee = [0j] * size
    for k in range(size // 2 + 1):
        z = matrices[k]
        en[k] = (z[0][0] * bn[k] + z[0][1] * be[k]) / mu
        ee[k] = (z[1][0] * bn[k] + z[1][1] * be[k]) / mu
        if k != 0 and not (size % 2 == 0 and k == size // 2):
            en[size - k] = en[k].conjugate()
            ee[size - k] = ee[k].conjugate()
    return _inverse_real(en), _inverse_real(ee)
