module

public import MitterLean.Operators.PolyWeyl
public import MitterLean.Operators.Bracket

@[expose] public section

/-!
# JSSC 2025 Lemma 2.13 (6), (7), (8) in the polynomial Weyl algebra

`MitterLean.PolyWeyl` contains items (0)–(5) of Jiao–Yau (2025), Lemma 2.13
(`lie_D_M`, `lie_D_D`, `lemma_2_13_1` … `lemma_2_13_5`).  This file adds the remaining explicit
expansions, for an arbitrary index type `σ`, an arbitrary commutative ring `R`, arbitrary
polynomial drift `f` and arbitrary indices (coincidences allowed):

* `lemma_2_13_6` : `[D_i², D_j²]`
* `lemma_2_13_7` : `[D_k², h D_i D_j]`
* `lemma_2_13_8` : `[g D_i D_j, h D_k]`

The right-hand sides agree term by term with the statement of Jiao–Yau (2025), Lemma 2.13.
The proofs evaluate both sides on an arbitrary polynomial `u` (operators in `WeylAlgebra σ R` are
determined by their action, `WeylAlgebra.ext`) and compare by the Leibniz rule and commutativity of
partial derivatives, as for `lemma_2_13_3`–`lemma_2_13_5`.

The second part gives (4)–(8) in the abstract derivation model of `MitterLean.Operators.Bracket`
(`F` a commutative `R`-algebra with pairwise commuting derivations `d i`), where only (1)–(3)
were available.

-/

namespace MitterLean.PolyWeyl.WeylAlgebra

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- JSSC Lemma 2.13 (6):
`[D_i², D_j²] = 4 ω_{ji} D_j D_i + 2 (∂_j ω_{ji}) D_i + 2 (∂_i ω_{ji}) D_j
  + ∂_i ∂_j ω_{ji} + 2 ω_{ji}²`. -/
theorem lemma_2_13_6 (f : σ → MvPolynomial σ R) (i j : σ) :
    ⁅(D f i) ^ 2, (D f j) ^ 2⁆ =
      M (4 * ω f j i) * D f j * D f i + M (2 * pderiv j (ω f j i)) * D f i +
        M (2 * pderiv i (ω f j i)) * D f j +
        M (pderiv i (pderiv j (ω f j i)) + 2 * ω f j i ^ 2) := by
  apply ext; intro u
  simp only [sq, Ring.lie_def, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
    LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, D_apply, coe_M,
    LinearMap.mulLeft_apply, ω, map_sub, map_add, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_comm i j]
  ring

/-- JSSC Lemma 2.13 (7):
`[D_k², h D_i D_j] = 2 (∂_k h) D_k D_i D_j + 2 h ω_{jk} D_i D_k + 2 h ω_{ik} D_k D_j
  + (∂_k² h) D_i D_j + 2 h (∂_i ω_{jk}) D_k + h (∂_k ω_{jk}) D_i + h (∂_k ω_{ik}) D_j
  + h ∂_i ∂_k ω_{jk}`. -/
theorem lemma_2_13_7 (f : σ → MvPolynomial σ R) (i j k : σ) (h : MvPolynomial σ R) :
    ⁅(D f k) ^ 2, M h * D f i * D f j⁆ =
      M (2 * pderiv k h) * D f k * D f i * D f j + M (2 * h * ω f j k) * D f i * D f k +
        M (2 * h * ω f i k) * D f k * D f j + M (pderiv k (pderiv k h)) * D f i * D f j +
        M (2 * h * pderiv i (ω f j k)) * D f k + M (h * pderiv k (ω f j k)) * D f i +
        M (h * pderiv k (ω f i k)) * D f j + M (h * pderiv i (pderiv k (ω f j k))) := by
  apply ext; intro u
  simp only [sq, Ring.lie_def, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
    LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, D_apply, coe_M,
    LinearMap.mulLeft_apply, ω, map_sub, map_add, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_comm k i, MvPolynomial.pderiv_comm k j, MvPolynomial.pderiv_comm i j]
  ring

/-- JSSC Lemma 2.13 (8):
`[g D_i D_j, h D_k] = g (∂_j h) D_i D_k + g (∂_i h) D_j D_k - h (∂_k g) D_i D_j
  + g h ω_{kj} D_i + g h ω_{ki} D_j + g (∂_i ∂_j h) D_k + g h ∂_i ω_{kj}`. -/
theorem lemma_2_13_8 (f : σ → MvPolynomial σ R) (i j k : σ) (g h : MvPolynomial σ R) :
    ⁅M g * D f i * D f j, M h * D f k⁆ =
      M (g * pderiv j h) * D f i * D f k + M (g * pderiv i h) * D f j * D f k -
        M (h * pderiv k g) * D f i * D f j + M (g * h * ω f k j) * D f i +
        M (g * h * ω f k i) * D f j + M (g * pderiv i (pderiv j h)) * D f k +
        M (g * h * pderiv i (ω f k j)) := by
  apply ext; intro u
  simp only [Ring.lie_def, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
    LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, D_apply, coe_M,
    LinearMap.mulLeft_apply, ω, map_sub, map_add, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_comm k i, MvPolynomial.pderiv_comm k j, MvPolynomial.pderiv_comm i j]
  ring

end MitterLean.PolyWeyl.WeylAlgebra

/-!
## The abstract derivation model (`MitterLean.Operators.Bracket`): items (4)–(8)
-/

namespace MitterLean

section Concrete

variable {R F ι : Type*} [CommRing R] [CommRing F] [Algebra R F]
variable (d : ι → Derivation R F F) (f : ι → F)

/-- JSSC Lemma 2.13 (4), derivation model: `[g D_i², h] = 2 g (∂_i h) D_i + g ∂_i² h`. -/
theorem lemma_2_13_4 (i : ι) (g h : F) :
    ⁅M R g * (D d f i) ^ 2, M R h⁆ =
      M R (2 * g * d i h) * D d f i + M R (g * d i (d i h)) := by
  ext u
  simp only [sq, Ring.lie_def, D, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
    map_sub, map_add]
  ring

/-- JSSC Lemma 2.13 (5), derivation model:
`[D_i², h D_j] = 2 (∂_i h) D_i D_j + 2 h ω_{ji} D_i + (∂_i² h) D_j + h ∂_i ω_{ji}`. -/
theorem lemma_2_13_5 (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j : ι) (h : F) :
    ⁅(D d f i) ^ 2, M R h * D d f j⁆ =
      M R (2 * d i h) * D d f i * D d f j + M R (2 * h * ω d f j i) * D d f i +
        M R (d i (d i h)) * D d f j + M R (h * d i (ω d f j i)) := by
  ext u
  simp only [sq, Ring.lie_def, D, ω, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
    map_sub, map_add, hd i j]
  ring

/-- JSSC Lemma 2.13 (6), derivation model. -/
theorem lemma_2_13_6 (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j : ι) :
    ⁅(D d f i) ^ 2, (D d f j) ^ 2⁆ =
      M R (4 * ω d f j i) * D d f j * D d f i + M R (2 * d j (ω d f j i)) * D d f i +
        M R (2 * d i (ω d f j i)) * D d f j +
        M R (d i (d j (ω d f j i)) + 2 * ω d f j i ^ 2) := by
  ext u
  simp only [sq, Ring.lie_def, D, ω, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
    map_sub, map_add, hd i j]
  ring

/-- JSSC Lemma 2.13 (7), derivation model. -/
theorem lemma_2_13_7 (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j k : ι) (h : F) :
    ⁅(D d f k) ^ 2, M R h * D d f i * D d f j⁆ =
      M R (2 * d k h) * D d f k * D d f i * D d f j + M R (2 * h * ω d f j k) * D d f i * D d f k +
        M R (2 * h * ω d f i k) * D d f k * D d f j + M R (d k (d k h)) * D d f i * D d f j +
        M R (2 * h * d i (ω d f j k)) * D d f k + M R (h * d k (ω d f j k)) * D d f i +
        M R (h * d k (ω d f i k)) * D d f j + M R (h * d i (d k (ω d f j k))) := by
  ext u
  simp only [sq, Ring.lie_def, D, ω, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
    map_sub, map_add, hd k i, hd k j, hd i j]
  ring

/-- JSSC Lemma 2.13 (8), derivation model. -/
theorem lemma_2_13_8 (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j k : ι) (g h : F) :
    ⁅M R g * D d f i * D d f j, M R h * D d f k⁆ =
      M R (g * d j h) * D d f i * D d f k + M R (g * d i h) * D d f j * D d f k -
        M R (h * d k g) * D d f i * D d f j + M R (g * h * ω d f k j) * D d f i +
        M R (g * h * ω d f k i) * D d f j + M R (g * d i (d j h)) * D d f k +
        M R (g * h * d i (ω d f k j)) := by
  ext u
  simp only [Ring.lie_def, D, ω, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
    map_sub, map_add, hd k i, hd k j, hd i j]
  ring

end Concrete

end MitterLean
