"""Exact examples for the smooth reduction in Appendix A."""

from math import factorial
import unittest

import sympy as sp

from weyl import Weyl


class Reduction(unittest.TestCase):
    def test_coordinate_extraction(self):
        x, y = coords = sp.symbols("x y")
        op = Weyl(coords)
        br = op.bracket
        u, v = (sp.Function(s)(*coords) for s in ("u", "v"))
        D, E = op.p[0], op.p[1] - x
        L = op.generator((0, x), x*y + y**2)
        A = op.compose(u, D) + op.compose(v, E) + sp.sin(y)
        for k in range(3):
            # Read repeated right brackets by differentiating the normal symbol.
            pure = A.diff(op.p[0], k+1)
            mixed = br(D, A.diff(op.p[0], k).diff(op.p[1]))
            self.assertEqual(pure, factorial(k+1)*u.diff(x, k))
            target = factorial(k)*(v.diff(x, k+1) + k*u.diff(x, k).diff(y))
            self.assertEqual(sp.expand(mixed-target), 0)
            if k < 2:
                A = br(L, A)

    def test_exponential_gauge_keeps_original_potential(self):
        x, y = coords = sp.symbols("x y")
        op = Weyl(coords)
        v = x*sp.sin(y)
        F = (0, x*y)
        f = tuple(a + v.diff(z) for a, z in zip(F, coords, strict=True))

        def potential(drift):
            return x**2 + sum(sp.diff(a, z) + a**2 for a, z in zip(drift, coords, strict=True))

        eta = potential(f)
        L = op.generator(f, eta)
        conjugated = op.compose(sp.exp(-v), op.compose(L, sp.exp(v)))
        self.assertEqual(sp.expand(conjugated - op.generator(F, eta)), 0)
        self.assertNotEqual(sp.expand(conjugated - op.generator(F, potential(F))), 0)

    def test_last_coefficient_and_tail_equation(self):
        x, y = coords = sp.symbols("x y")
        op = Weyl(coords)
        a, b = sp.symbols("a b")
        p = a*y + b
        eta = x**2 + x*y + sp.Function("g")(y)
        L = op.generator((0, x), eta)
        # The operator can have order two in x. Only its y action matters.
        A = x*op.p[0]**2 + p*(op.p[1]-x)
        for k in range(1, 4):
            A = op.bracket(L, A)
            B = A.diff(op.p[1], k)
            self.assertEqual(B.diff(op.p[1]), 2*a if k == 1 else 0)
            if k >= 2:
                C = A.diff(op.p[1], k-1)
                tail = (p*eta.diff(y, 2) + 3*a*eta.diff(y)).diff(y, k-2)
                error = sp.expand(C - factorial(k-1)*tail/2)
                self.assertTrue(error.is_polynomial(*coords, *op.p))

    def test_horizontal_field_detects_mixed_derivative(self):
        s, u, y = coords = sp.symbols("s u y")
        op = Weyl(coords)
        br = op.bracket
        eta = s*y**2 + u**2 + sp.Function("g")(y)
        L = op.generator((0, s**2, 0), eta)
        Y = br(L, op.p[0])
        r = eta.diff(s, y)/2
        self.assertEqual(br(op.p[2], Y), r)
        T = br(L, Y)
        self.assertNotEqual(op.component(T, 2), 0)
        self.assertEqual(br(T, y), r)
        h = sp.Function("h")(y) + s**3*y + u*y**2
        error = sp.expand(br(T, h) - r*h.diff(y))
        self.assertTrue(error.is_polynomial(*coords, *op.p))

    def test_separated_drift(self):
        x, u, y = coords = sp.symbols("x u y")
        op = Weyl(coords)
        b = sp.Function("b")(y)
        eta = x**2 + u**2 + b.diff(y) + b**2
        L = op.generator((0, 0, b), eta)
        reduced = op.generator((0, 0, 0), x**2 + u**2)
        for A in (L, reduced):
            for i in range(2):
                self.assertEqual(op.bracket(A, coords[i]), op.p[i])
                self.assertEqual(op.bracket(A, op.p[i]), coords[i])
            self.assertEqual(op.bracket(op.bracket(A, y), y), 1)

    def test_weight_zero_offsets(self):
        x, y, z, a, b, c, t = sp.symbols("x y z a b c t")
        theta = x*y*z + x**3 + y + z**5
        observation = x**2 + y*z + x
        # Weights (1, 2, 0) leave the offset c in the leading form.
        shift = {x: x/t+a, y: y/t**2+b, z: z+c}
        cubic = sp.expand(t**3*theta.xreplace(shift)).subs(t, 0)
        self.assertEqual(sp.expand(cubic - x*y*(z+c) - x**3), 0)
        B = theta - observation**2
        fourth = sp.expand(t**4*B.xreplace(shift)).subs(t, 0)
        self.assertEqual(sp.expand(fourth + (x**2+y*(z+c))**2), 0)
