"""Section 8. Leading quartic cancellation and growth in the full phase space."""

import unittest

import sympy as sp

from weyl import Weyl


class WeightedSymbols(unittest.TestCase):
    def test_quartic_identity(self):
        u, v, a, b, c = sp.symbols("u v a b c")
        G = sp.Matrix([[a, b], [b, c]])
        x = sp.Matrix([u, v])
        q = x.dot(G * x) / 2
        self.assertEqual(sp.expand(sp.hessian(q**2, x) / 2
                                   - (G * x) * (G * x).T - q * G), sp.zeros(2))

    def test_gauge_and_weighted_growth(self):
        s, u, v, y = x = sp.symbols("s u v y")
        op = Weyl(x)
        xi = sp.Matrix(op.p)
        Z = xi[-1]
        # The two test eigenvalues have opposite signs. The matrix is not diagonal.
        G = sp.Matrix([[1, 2], [2, 1]])
        q = sp.Matrix([u, v]).dot(G * sp.Matrix([u, v])) / 2
        omega = sp.Matrix([[0, 1, -2, 4], [-1, 0, 0, 3], [2, 0, 0, 1], [-4, -3, -1, 0]])
        drift = omega.T * sp.Matrix(x) / 2 + sp.Matrix([0, 0, 0, q])
        chi = s * v * y + y**4 + u * v**3
        gradient = sp.Matrix([chi.diff(t) for t in x])
        f = drift + gradient
        curl = lambda g: g.jacobian(x).T - g.jacobian(x)
        self.assertEqual(sp.expand(curl(f) - curl(drift)), sp.zeros(4))
        self.assertEqual(curl(drift)[:3, :3], omega[:3, :3])
        eta = q**2 + s*y**2 + u**3 + s - y
        L = op.generator(drift, eta)
        ell = op.component(L, 4, weights=(1, 2))
        self.assertEqual(sp.expand(ell - xi.dot(xi) / 2 + q * Z), 0)
        self.assertEqual(op.poisson(ell, Z), 0)
        for sign, eigenvalue in ((1, 3), (-1, -1)):
            zeta = xi[1] + sign * xi[2]
            A = zeta
            symbol = zeta
            for j in range(1, 5):
                symbol = op.poisson(ell, symbol)
                expected = eigenvalue**j * (u + sign * v) * Z**j
                self.assertEqual(sp.expand(symbol - expected), 0)
                self.assertEqual(op.component(symbol, 2*j + 1, (1, 2)), symbol)
                if j == 1:
                    A = op.bracket(L, A)
                    self.assertEqual(op.component(A, 3, (1, 2)), symbol)
                symbol = op.poisson(ell, symbol)
                self.assertEqual(sp.expand(symbol - eigenvalue**j * zeta * Z**j), 0)
