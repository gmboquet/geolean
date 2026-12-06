"""Analytic and adverse controls for the SI-unit MT reference operator."""

import math

import pytest

from geolean.core.mt_induction import MU0_H_PER_M, apply_mt_impedance_si


def test_constant_cross_component_response_and_units():
    size = 8
    b_north = [MU0_H_PER_M * x for x in (0, 1, 2, 1, 0, -1, -2, -1)]
    b_east = [MU0_H_PER_M * x for x in (2, 1, 0, -1, -2, -1, 0, 1)]
    impedance = [[[0, 2], [3, 0]] for _ in range(size // 2 + 1)]
    en, ee = apply_mt_impedance_si(b_north, b_east, 60, impedance)
    assert en == pytest.approx([2 * b / MU0_H_PER_M for b in b_east], abs=1e-13)
    assert ee == pytest.approx([3 * b / MU0_H_PER_M for b in b_north], abs=1e-13)


def test_quadrature_response_checks_fourier_phase_and_odd_length():
    for size in (8, 9):
        north = [MU0_H_PER_M * math.cos(2 * math.pi * n / size) for n in range(size)]
        zero = [0.0] * size
        impedance = [[[0j, 0j], [0j, 0j]] for _ in range(size // 2 + 1)]
        impedance[1] = [[1j, 0j], [0j, 0j]]
        en, ee = apply_mt_impedance_si(north, zero, 60, impedance)
        assert en == pytest.approx([-math.sin(2 * math.pi * n / size) for n in range(size)], abs=1e-13)
        assert ee == pytest.approx(zero, abs=1e-13)


@pytest.mark.parametrize("period,mu", [(0, MU0_H_PER_M), (60, -1), (math.nan, MU0_H_PER_M)])
def test_invalid_sampling_or_permeability_rejected(period, mu):
    with pytest.raises(ValueError):
        apply_mt_impedance_si([0, 0], [0, 0], period, [[[0, 0], [0, 0]], [[0, 0], [0, 0]]], permeability_h_per_m=mu)


def test_complex_nyquist_and_wrong_impedance_shape_rejected():
    with pytest.raises(ValueError, match="Nyquist"):
        apply_mt_impedance_si([0, 0], [0, 0], 60, [[[0, 0], [0, 0]], [[1j, 0], [0, 0]]])
    with pytest.raises(ValueError, match="2x2"):
        apply_mt_impedance_si([0, 0], [0, 0], 60, [[[0]], [[0]]])
