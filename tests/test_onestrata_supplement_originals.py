from decimal import Context, Decimal
from itertools import product
import unittest

from tools.replay_onestrata_supplement_originals import _likelihood, _target_mass


class OriginalSupplementReplayTests(unittest.TestCase):
    def test_forward_and_backward_masses_match_independent_path_enumeration(self):
        rows = ((1, 2, 3), (0, 1, 5), (4, 3, 2), (0, 3, 2))
        intervals = [[(Decimal(weight), Decimal(weight)) for weight in row] for row in rows]
        for target in range(len(rows)):
            enumerated = [0, 0, 0]
            for path in product(range(3), repeat=len(rows)):
                if tuple(sorted(path, reverse=True)) == path:
                    weight = 1
                    for row, bin_index in zip(rows, path, strict=True):
                        weight *= row[bin_index]
                    enumerated[path[target]] += weight
            self.assertEqual(_target_mass(intervals, target), [(mass, mass) for mass in enumerated])

    def test_window_enclosures_retain_inside_outside_and_capped_weights(self):
        grid = list(map(Decimal, (0, 1, 20)))
        factors = _likelihood(grid, (Decimal(1), Decimal(2)), Decimal(3), Decimal(2))
        reference = Context(prec=100)
        for (lower, upper), exponent in zip(factors, (reference.divide(-1, 3), 0, -2), strict=True):
            exact_approximation = reference.exp(exponent)
            self.assertLessEqual(lower, exact_approximation)
            self.assertLessEqual(exact_approximation, upper)
        self.assertEqual(factors[1], (1, 1))
