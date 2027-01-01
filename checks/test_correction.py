"""Sections 7 and 8. Normalization of W and the three residual multipliers."""

import unittest

import sympy as sp

from weyl import Weyl


class Correction(unittest.TestCase):
    def test_euler_normalization(self):
        s, t, u, y = x = sp.symbols("s t u y")
        op = Weyl(x)
        br = op.bracket
        f = (0, s, t - s, s + 3*t + u**2 + 2*u*y)
        D = [p - a for p, a in zip(op.p, f, strict=True)]
        K = s*D[0] + t*D[1]
        phi = u**2 + 2*u*y + y**2
        extra = s**2 - 3*s*t + 2*t**2
        W = D[-1] + phi + extra + 5*s - 2*t
        J = br(K, W)
        primitive = sp.expand((br(K, J) - J) / 2)
        self.assertEqual(primitive, extra)
        normalized = sp.expand(W - primitive - 5*s + 2*t)
        self.assertEqual(sp.expand(normalized - D[-1] - phi), 0)
        self.assertEqual([br(A, normalized) for A in D[:-1]], [-1, -3, 0])

    def test_residuals_after_jacobi_vanishing(self):
        s, u, v, y = x = sp.symbols("s u v y")
        op = Weyl(x)
        br = op.bracket
        eta = sp.Function("eta")(*x)
        a, b, c, beta = sp.symbols("a b c beta")
        # Include the constant case, a nonzero support contact and a varying visible block.
        for G in (sp.zeros(2), sp.Matrix([[2, 1], [1, -3]])):
            with self.subTest(G=G):
                q = sp.Matrix([u, v]).dot(G * sp.Matrix([u, v])) / 2
                f = sp.Matrix([0, s, u**2 + 2*u*v, c*s + q + 2*v])
                omega = f.jacobian(x).T - f.jacobian(x)
                phi = q + a*u + b*v + beta*y
                D = sp.Matrix(op.p) - f
                W = D[-1] + phi
                L = op.generator(f, eta)
                Y = [br(L, A) for A in D]
                F = [br(A, W) for A in D[:3]]
                self.assertEqual(F, [-c, a, b - 2])
                t = br(L, W) - sum(r * A for r, A in zip(F, D[:3], strict=True)) - beta*W
                self.assertEqual(sp.expand(t - eta.diff(y)/2 + beta*phi), 0)
                h = Y[0] - sum(omega[0, i] * D[i] for i in range(3)) - omega[0, 3] * W
                self.assertEqual(sp.expand(h - eta.diff(s)/2 + c*phi), 0)
                for i in (1, 2):
                    for j in (1, 2):
                        h = br(D[i], Y[j])
                        h -= sum(omega[j, k].diff(x[i]) * D[k] for k in range(3))
                        h -= G[j-1, i-1] * W
                        expected = eta.diff(x[i], x[j])/2 - omega.row(i).dot(omega.row(j))
                        expected -= G[j-1, i-1] * phi
                        self.assertEqual(sp.expand(h - expected), 0)
