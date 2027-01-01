"""Sections 2–5. Bracket signs, support, tensor contraction, and energy."""

import unittest

import sympy as sp

from weyl import Weyl


class Structure(unittest.TestCase):
    def test_generator_brackets_and_support(self):
        u, v, y = x = sp.symbols("u v y")
        op = Weyl(x)
        br = op.bracket
        f = sp.Matrix([v*y, u**2 - 2*y, u*v + u*y])
        eta = sp.Function("eta")(*x)
        omega = f.jacobian(x).T - f.jacobian(x)
        D = sp.Matrix(op.p) - f
        L = op.generator(f, eta)
        p, q = u**2 + v**2, u*y + v**3
        self.assertEqual(br(br(L, p), q), 2*u*y + 6*v**3)
        for i in range(3):
            self.assertEqual(sp.expand(br(L, x[i]) - D[i]), 0)
            expected = omega.row(i).dot(D) + eta.diff(x[i])/2
            expected += sum(omega[i, j].diff(x[j]) for j in range(3)) / 2
            self.assertEqual(sp.expand(br(L, D[i]) - expected), 0)
            for j in range(3):
                self.assertEqual(br(D[j], D[i]), sp.expand(omega[i, j]))
        for support in ((0,), (0, 1), (0, 2), (0, 1, 2)):
            p = sum(x[i]**2 for i in support)
            K = (br(L, p) - len(support))/2
            K1 = br(L, K)
            P = br(K1, K) - 2*K1
            self.assertEqual(op.component(P, 2), 0)
            for j in range(3):
                R = sum(x[i] * omega[i, j] for i in support)
                self.assertEqual(sp.expand(br(D[j], K) - int(j in support)*D[j] - R), 0)
                euler = sum(x[i]*R.diff(x[i]) for i in support)
                self.assertEqual(sp.expand(P.diff(op.p[j]) + euler + (2 - 3*(j in support))*R), 0)

    def test_tensor_sum_of_squares(self):
        # Check the expansion before imposing the compatibility equations.
        x = sp.symbols("u:3")
        A = sp.zeros(3)
        for i in range(3):
            for j in range(i):
                A[i, j] = sum(sp.Symbol(f"a{i}{j}{k}") * x[k] for k in range(3))
                A[j, i] = -A[i, j]
        M = A * A.T
        b = [sum(A[j, a].diff(x[j]) for j in range(3)) for a in range(3)]
        for i in range(3):
            error = sum(M[i, i].diff(x[j], 2) + M[j, j].diff(x[i], 2)
                        - 2*M[i, j].diff(x[i], x[j]) for j in range(3))
            squares = 0
            for j in range(3):
                for a in range(3):
                    p, q = A[i, a].diff(x[j]), A[j, a].diff(x[i])
                    squares += p**2 + q**2 + (p - q)**2
            contraction = sum(A[i, a].diff(x[i])*b[a] for a in range(3))
            self.assertEqual(sp.expand(squares - 2*contraction - error), 0)

    def test_energy_and_tail_square(self):
        u, y = x = sp.symbols("u y")
        psi = sp.Function("psi")(*x)
        f = [sp.Function(name)(*x) for name in ("f", "g")]
        for i, t in enumerate(x):
            lhs = psi**2 * (f[i].diff(t) + f[i]**2)
            rhs = (psi*f[i] - psi.diff(t))**2 - psi.diff(t)**2 + (psi**2 * f[i]).diff(t)
            self.assertEqual(sp.expand(lhs - rhs), 0)
        op = Weyl(x)
        br = op.bracket
        eta = sp.Function("eta")(*x)
        drift = (u**2 + y, u + y**3)
        L = op.generator(drift, eta)
        U = y * (op.p[1] - drift[1])
        top = y * eta.diff(y)
        result = br(U, br(L, U)) + 2*br(L, U)
        self.assertEqual(sp.expand(2*result - y*top.diff(y) - 2*top), 0)
