"""Section 6. Verify the dilation identities and the divided-power recurrence."""

from math import factorial
import unittest

import sympy as sp

from weyl import Weyl


class Dilation(unittest.TestCase):
    def test_brackets_with_translated_coordinate(self):
        v, x, y = sp.symbols("v x y")
        a, b, c, d = sp.symbols("a b c d")
        op = Weyl((v, x, y))
        br = op.bracket
        z = y + 2
        drift = (0, b * v, c * z * v + (a + d * z) * x)
        rho = z * drift[-1] + v**2 + v * x + z**4
        # Here eta_v = 2 c rho - c, so P is obtained from Y_v.
        eta = sp.integrate(2 * c * rho - c, v) + x**2 * z
        L = op.generator(drift, eta)
        D = [p - f for p, f in zip(op.p, drift, strict=True)]
        P = sp.expand(z * D[2] + rho)
        self.assertEqual(sp.expand(br(L, D[0]) - b * D[1] - c * P), 0)
        U = rho.diff(y, 2)
        for i, slope in enumerate((c, d)):
            self.assertEqual(br(D[i], P).diff(y), 0)
            self.assertEqual(U.diff(op.x[i]), 2 * slope)
        first = br(P, L)
        H = sp.expand(br(P, first) + 3 * first + 2 * L)
        self.assertEqual(br(br(L, z), z), 1)
        self.assertEqual(sp.expand(br(H, z) + z * U), 0)
        self.assertEqual(op.component(H, 2), op.p[0]**2 + op.p[1]**2)
        self.assertEqual(br(br(H, U), U), 8 * (c**2 + d**2))

    def test_divided_power_recurrence(self):
        # A small model satisfying just the three commutator identities.
        v, z = sp.symbols("v z")
        op = Weyl((v, z))
        V, Z = op.p
        br = op.bracket
        L = (V**2 + Z**2) / 2 - v * z * Z
        P = z * Z
        H = sp.expand(br(P, br(P, L)) + 3 * br(P, L) + 2 * L)
        U = 2 * v
        self.assertEqual(br(br(H, U), U), 8)
        B = 2 * L
        T = br(H, br(H, B) / 2)
        for j in range(2, 9, 2):
            C = br(H, B) / j
            for m in (0, 1, 3):
                # Test operator identities in right normal order, before applying to 1.
                J = z**(m + j) / factorial(m + j)
                for operator, leading in ((B, 1), (C, U)):
                    value = sp.expand(op.compose(operator, J) * factorial(m))
                    self.assertEqual(value.coeff(z, m), leading)
                    self.assertTrue(all(value.coeff(z, i) == 0 for i in range(m)))
            for k in range(j, 9, 2):
                value = op.apply(B, z**k / factorial(k)).subs(z, 0)
                self.assertEqual(value, int(j == k))
            B = br(T, C) / 8
