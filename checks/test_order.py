"""Section 7. Compute the third bracket and compare its two descriptions."""

import unittest

import sympy as sp

from weyl import Weyl


class OrderSymbols(unittest.TestCase):
    def test_jacobi_and_last_derivative(self):
        s, u, v, y = x = sp.symbols("s u v y")
        op = Weyl(x)
        br = op.bracket
        xi = sp.Matrix(op.p)
        f = (0, s, u**2 - v, s + 2*u*v - v**2 + (3*u + 2*v)*y)
        phi = u**2 + 3*u*v + v**2 + (3*u + 2*v)*y - 2*y**2 + v
        eta = u**4 + y*v**3 + 2*s*y**2 + y**4
        L = op.generator(f, eta)
        W = xi[-1] - f[-1] + phi
        T = br(L, W)
        Q = br(L, T)
        P = br(L, Q)
        self.assertLessEqual(sp.Poly(P, *xi).total_degree(), 2)
        J = sp.Matrix(4, 4, lambda i, j: T.diff(x[i], xi[j]))
        self.assertTrue(all(entry.is_number for entry in J))
        e = J[3, 3]
        rho = sp.expand(br(W, T) - e * W)
        self.assertTrue(rho.free_symbols.isdisjoint(xi))
        self.assertEqual(sp.expand(br(W, Q) - e * T - br(L, rho)), 0)
        self.assertEqual(sp.expand(br(W, P) - br(Q, T) - e * Q - br(L, br(L, rho))), 0)
        self.assertEqual(sp.expand(op.component(Q, 2) - xi.dot(J * xi)), 0)
        H = op.component(P, 2).diff(y)
        # The example need not have finite rank. Retain the Hessian of rho.
        C = J.T * (J + J.T) + e * J + sp.hessian(rho, x)
        self.assertEqual(sp.expand(H - xi.dot(C * xi)), 0)
        self.assertEqual(sp.expand(C[3, 3] - rho.diff(y, 2)
                                   - J[:, 3].dot(J[:, 3]) - 2*e**2), 0)
        for i in range(3):
            for j in range(3):
                self.assertEqual(br(br(P, x[i]), x[j]).diff(y), H.diff(xi[i], xi[j]))

    def test_diagonals_with_symbolic_slopes(self):
        a, b, c, d, f, e, h = sp.symbols("a b c d f e h", real=True)
        J = sp.Matrix([[0, 0, 0, 0], [0, a, b, d], [0, b, c, f], [0, 0, 0, e]])
        C = J.T * (J + J.T) + e * J + sp.diag(h, 0, 0, 0)
        self.assertEqual(sp.expand(C[3, 3]), d**2 + f**2 + 3*e**2)
        reduced = C.subs({d: 0, e: 0, f: 0})
        self.assertEqual(reduced[1, 1], 2 * a**2 + 2 * b**2)
        self.assertEqual(reduced[2, 2], 2 * b**2 + 2 * c**2)
