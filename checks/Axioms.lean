import MitterLean
import Lean.Util.CollectAxioms

open Lean MitterLean MitterLean.CorankOnePolynomial

/- Fail if any public result uses a nonstandard axiom. -/
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``strongMitterCorankOne, ``affineSmoothObservations, ``smoothMultiplierDimension,
      ``smooth_multiplier_polynomial,
      ``strongMitterOperator, ``strongMitterPolynomial,
      ``multiplier_degree_le_one, ``affineObservations, ``affineSmoothMultiplier,
      ``affineWithPolynomialDrift] do
    let axioms ← collectAxioms name
    logInfo m!"{name} depends on {axioms}"
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
