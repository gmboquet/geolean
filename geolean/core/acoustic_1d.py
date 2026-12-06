"""SI-unit acoustic field-equation reference for seismic approximation V&V.

The 1D lossless first-order equations are

    rho(x) * d_t v = -d_x p,       d_t p = -K(x) * d_x v.

Pressure occupies cell centres and particle velocity cell faces. A leapfrog
update uses p at integer times and v at half times. This is a deliberately
small transparent reference, not a 3D elastic simulator or F3 survey model.
It can check conservation, propagation, impedance reflection, CFL and the
small-contrast post-stack approximation used by a separate seismic workflow.
"""

from __future__ import annotations

import math
from collections.abc import Sequence


def reflection_coefficient(z_incident: float, z_transmitted: float) -> float:
    """Exact normal-incidence pressure reflection for positive impedances."""
    a, b = float(z_incident), float(z_transmitted)
    if not all(math.isfinite(z) and z > 0 for z in (a, b)):
        raise ValueError("acoustic impedances must be finite and positive")
    return (b - a) / (b + a)


def log_impedance_reflectivity(z_incident: float, z_transmitted: float) -> float:
    """First-order post-stack approximation: one half log-impedance contrast."""
    a, b = float(z_incident), float(z_transmitted)
    if not all(math.isfinite(z) and z > 0 for z in (a, b)):
        raise ValueError("acoustic impedances must be finite and positive")
    return 0.5 * math.log(b / a)


def simulate_acoustic_1d(
    density_kg_m3: Sequence[float],
    bulk_modulus_pa: Sequence[float],
    dx_m: float,
    dt_s: float,
    steps: int,
    initial_pressure_pa: Sequence[float],
    initial_face_velocity_m_s_at_half_step: Sequence[float],
) -> dict:
    """Evolve a closed 1D acoustic column with reflective zero-flux ends.

    The caller provides face velocity at t=dt/2, pressure at t=0, and zero
    endpoint face velocities. Face density is the arithmetic mean of adjacent
    cell densities. The returned velocity is at t=(steps+1/2)dt. CFL <= 1
    is required. No absorbing boundary, source, attenuation or elasticity is
    silently assumed.
    """
    rho = [float(x) for x in density_kg_m3]
    bulk = [float(x) for x in bulk_modulus_pa]
    p = [float(x) for x in initial_pressure_pa]
    v = [float(x) for x in initial_face_velocity_m_s_at_half_step]
    n = len(rho)
    if n < 3 or len(bulk) != n or len(p) != n or len(v) != n + 1:
        raise ValueError("need N>=3 cells, N cell pressures and N+1 face velocities")
    dx, dt = float(dx_m), float(dt_s)
    if not all(math.isfinite(x) and x > 0 for x in (dx, dt)):
        raise ValueError("dx and dt must be finite and positive")
    if isinstance(steps, bool) or not isinstance(steps, int) or steps < 0:
        raise ValueError("steps must be a nonnegative integer")
    if not all(math.isfinite(x) and x > 0 for x in rho + bulk):
        raise ValueError("density and bulk modulus must be finite and positive")
    if not all(math.isfinite(x) for x in p + v):
        raise ValueError("initial fields must be finite")
    if v[0] != 0 or v[-1] != 0:
        raise ValueError("closed-column endpoint velocities must be zero")
    cmax = max(math.sqrt(bulk[i] / rho[i]) for i in range(n))
    cfl = cmax * dt / dx
    if cfl > 1:
        raise ValueError(f"unstable acoustic CFL {cfl:g} exceeds one")
    face_rho = [0.5 * (rho[i - 1] + rho[i]) for i in range(1, n)]
    pressure_over_bulk_initial = dx * sum(p[i] / bulk[i] for i in range(n))
    for _ in range(steps):
        p = [p[i] - bulk[i] * dt * (v[i + 1] - v[i]) / dx for i in range(n)]
        v = [0.0] + [v[i] - dt * (p[i] - p[i - 1]) / (dx * face_rho[i - 1])
                     for i in range(1, n)] + [0.0]
    pressure_over_bulk_final = dx * sum(p[i] / bulk[i] for i in range(n))
    energy = dx * (sum(p[i] * p[i] / (2 * bulk[i]) for i in range(n))
                   + sum(face_rho[i - 1] * v[i] * v[i] / 2 for i in range(1, n)))
    return {
        "pressure_pa": p,
        "face_velocity_m_s_at_half_step": v,
        "pressure_time_s": steps * dt,
        "velocity_time_s": (steps + 0.5) * dt,
        "cfl": cfl,
        "pressure_over_bulk_integral_initial_m": pressure_over_bulk_initial,
        "pressure_over_bulk_integral_final_m": pressure_over_bulk_final,
        "pressure_over_bulk_balance_residual_m": pressure_over_bulk_final - pressure_over_bulk_initial,
        "discrete_staggered_energy_j_m2": energy,
    }
