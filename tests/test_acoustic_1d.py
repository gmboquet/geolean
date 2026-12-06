"""Independent propagation, conservation and adverse controls for acoustics."""
import math

import pytest

from geolean.core.acoustic_1d import (
    log_impedance_reflectivity,
    reflection_coefficient,
    simulate_acoustic_1d,
)


def _gaussian_error(dx):
    n = round(1000 / dx)
    speed, rho, impedance = 100.0, 1000.0, 100000.0
    dt = 0.5 * dx / speed
    steps = round(2.0 / dt)
    sigma, x0 = 30.0, 250.0
    pulse = lambda x: math.exp(-0.5 * ((x - x0) / sigma) ** 2)
    pressure = [pulse((i + 0.5) * dx) for i in range(n)]
    velocity = [0.0] + [pulse(i * dx - speed * dt / 2) / impedance
                        for i in range(1, n)] + [0.0]
    run = simulate_acoustic_1d([rho] * n, [rho * speed**2] * n,
                               dx, dt, steps, pressure, velocity)
    exact = [pulse((i + 0.5) * dx - speed * run["pressure_time_s"])
             for i in range(n)]
    rms = math.sqrt(sum((a - b) ** 2 for a, b in zip(run["pressure_pa"], exact)) / n)
    return rms, run


def test_gaussian_travel_refines_and_conserves_closed_column_integral():
    coarse, run1 = _gaussian_error(4.0)
    fine, run2 = _gaussian_error(2.0)
    assert fine < coarse / 3
    assert fine < 0.001
    for run in (run1, run2):
        assert run["cfl"] == pytest.approx(0.5)
        assert abs(run["pressure_over_bulk_balance_residual_m"]) < 1e-18
        assert run["discrete_staggered_energy_j_m2"] > 0


def test_exact_interface_and_log_approximation_are_distinct():
    assert reflection_coefficient(1.0, 2.0) == pytest.approx(1 / 3)
    assert log_impedance_reflectivity(1.0, 2.0) == pytest.approx(0.5 * math.log(2))
    assert abs(log_impedance_reflectivity(1.0, 2.0) - 1 / 3) > 0.01
    assert reflection_coefficient(2.0, 1.0) == pytest.approx(-1 / 3)


def test_cfl_and_invalid_physical_state_rejected():
    kwargs = dict(density_kg_m3=[1.0] * 3, bulk_modulus_pa=[100.0] * 3,
                  dx_m=1.0, steps=1, initial_pressure_pa=[0.0, 1.0, 0.0],
                  initial_face_velocity_m_s_at_half_step=[0.0] * 4)
    with pytest.raises(ValueError, match="CFL"):
        simulate_acoustic_1d(dt_s=0.11, **kwargs)
    with pytest.raises(ValueError, match="endpoint"):
        simulate_acoustic_1d(dt_s=0.05, **(kwargs | {
            "initial_face_velocity_m_s_at_half_step": [1.0, 0.0, 0.0, 0.0]}))
    with pytest.raises(ValueError, match="positive"):
        reflection_coefficient(0.0, 1.0)
