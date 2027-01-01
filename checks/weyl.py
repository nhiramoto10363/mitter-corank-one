"""Exact right-ordered differential operators for small regression examples."""

from itertools import product
from math import factorial, prod

import sympy as sp


class Weyl:
    """Represent operators by polynomials in commuting position and momentum symbols."""

    def __init__(self, coordinates):
        self.x = tuple(coordinates)
        self.p = sp.symbols(f"p:{len(self.x)}")

    def _contractions(self, left, right):
        """All Leibniz terms in left ∘ right with at least one contraction."""
        # Enumerate only the multi-indices that differentiate a monomial on the left.
        indices = set()
        for powers in sp.Poly(left, *self.p).monoms():
            indices.update(product(*(range(a + 1) for a in powers)))
        indices.discard((0,) * len(self.x))
        for alpha in sorted(indices):
            a = sp.diff(left, *zip(self.p, alpha, strict=True))
            b = sp.diff(right, *zip(self.x, alpha, strict=True))
            yield a * b / prod(map(factorial, alpha))

    def compose(self, left, right):
        return sp.expand(left * right + sum(self._contractions(left, right)))

    def bracket(self, left, right):
        return sp.expand(sum(self._contractions(left, right)) -
                         sum(self._contractions(right, left)))

    def poisson(self, left, right):
        return sp.expand(sum(sp.diff(left, p) * sp.diff(right, x)
                             - sp.diff(left, x) * sp.diff(right, p)
                             for x, p in zip(self.x, self.p, strict=True)))

    def component(self, operator, order, weights=(0, 1)):
        """Take one homogeneous component. Ordinary order ignores position degree."""
        t = sp.Dummy("t")
        scale = {x: x * t**weights[0] for x in self.x}
        scale.update({p: p * t**weights[1] for p in self.p})
        return sp.expand(operator.xreplace(scale)).coeff(t, order)

    def generator(self, drift, eta):
        pairs = zip(self.x, self.p, drift, strict=True)
        return sp.expand((sum((p - f)**2 - sp.diff(f, x) for x, p, f in pairs) - eta) / 2)

    def apply(self, operator, function):
        return self.compose(operator, function).subs(dict.fromkeys(self.p, 0))
