module

public import MitterLean.StrongMitter
public import MitterLean.MultiplierSpace

/-!
# The strong Mitter conjecture in linear corank one

Start with `MitterLean.strongMitterCorankOne` for smooth drift and
observations on the whole state space. The observation and dimension
corollaries are `MitterLean.affineSmoothObservations` and
`MitterLean.smoothMultiplierDimension`.

The polynomial version is
`MitterLean.CorankOnePolynomial.strongMitterPolynomial`. The bridge
between the two versions is `MitterLean.SmoothModel.polynomial_data`.
See `docs/proof-map.md` or `docs/proof-map.ja.md` for the correspondence
with the manuscript.
-/
