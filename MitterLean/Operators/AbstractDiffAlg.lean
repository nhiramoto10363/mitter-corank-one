module

public import MitterLean.Operators.Bracket

@[expose] public section

/-! # The unit-covariance generator for a commutative differential algebra -/

namespace MitterLean.AbstractDiffAlg

/-- Local Lie algebra structure on `Module.End R F` via the associative commutator bracket. -/
local instance instLieRingEnd {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F] :
    LieRing (Module.End R F) :=
  LieRing.ofAssociativeRing

local instance instLieAlgebraEnd {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F] :
    LieAlgebra R (Module.End R F) :=
  LieAlgebra.ofAssociativeAlgebra

section BasicEndHelpers

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]

private theorem end_neg_mul (X Y : Module.End R F) :
    (-X) * Y = -(X * Y) := by
  ext u; simp

private theorem end_smul_lie (a : R) (X Y : Module.End R F) :
    ⁅a • X, Y⁆ = a • ⁅X, Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem end_lie_smul (a : R) (X Y : Module.End R F) :
    ⁅X, a • Y⁆ = a • ⁅X, Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem end_sub_lie (X Y Z : Module.End R F) :
    ⁅X - Y, Z⁆ = ⁅X, Z⁆ - ⁅Y, Z⁆ := by
  ext u
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
  abel

private theorem end_add_lie (X Y Z : Module.End R F) :
    ⁅X + Y, Z⁆ = ⁅X, Z⁆ + ⁅Y, Z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private theorem end_lie_add (X Y Z : Module.End R F) :
    ⁅X, Y + Z⁆ = ⁅X, Y⁆ + ⁅X, Z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private theorem end_lie_neg (X Y : Module.End R F) :
    ⁅X, -Y⁆ = -⁅X, Y⁆ := by
  ext u
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, map_neg]
  abel

private theorem end_lie_skew (X Y : Module.End R F) :
    ⁅X, Y⁆ = -⁅Y, X⁆ := by
  simp only [Ring.lie_def]; abel

private theorem end_sum_lie {ι : Type*} (s : Finset ι) (g : ι → Module.End R F)
    (y : Module.End R F) :
    ⁅∑ i ∈ s, g i, y⁆ = ∑ i ∈ s, ⁅g i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ring.lie_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, end_add_lie, ih]

theorem M_add (g h : F) : MitterLean.M R (g + h) = MitterLean.M R g + MitterLean.M R h := by
  ext u; simp [add_mul]

theorem M_sub (g h : F) : MitterLean.M R (g - h) = MitterLean.M R g - MitterLean.M R h := by
  ext u; simp [sub_mul]

theorem M_neg (g : F) : MitterLean.M R (-g) = -MitterLean.M R g := by
  ext u; simp

theorem M_zero : MitterLean.M R (0 : F) = 0 := by
  ext u; simp

theorem M_one : MitterLean.M R (1 : F) = 1 := by
  ext u; simp

theorem M_smul (a : R) (g : F) : MitterLean.M R (a • g) = a • MitterLean.M R g := by
  ext u; simp

theorem M_algebraMap (a : R) :
    MitterLean.M R (algebraMap R F a) = a • (1 : Module.End R F) := by
  ext u
  simp [Algebra.smul_def]

theorem M_sum {ι : Type*} (s : Finset ι) (g : ι → F) :
    MitterLean.M R (∑ i ∈ s, g i) = ∑ i ∈ s, MitterLean.M R (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, M_add, ih]

theorem M_injective : Function.Injective (MitterLean.M R (F := F)) := by
  intro g h hEq
  have := congrArg (fun P : Module.End R F => P 1) hEq
  simpa using this

theorem lie_M_M (g h : F) : ⁅MitterLean.M R g, MitterLean.M R h⁆ = 0 := by
  ext u
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply]
  ring

theorem ω_antisymm {σ : Type*} (d : σ → Derivation R F F) (f : σ → F) (i j : σ) :
    MitterLean.ω d f i j = -MitterLean.ω d f j i := by
  unfold MitterLean.ω; ring

theorem ω_self {σ : Type*} (d : σ → Derivation R F F) (f : σ → F) (i : σ) :
    MitterLean.ω d f i i = 0 := by
  unfold MitterLean.ω; ring

theorem ω_cyclic {σ : Type*} (d : σ → Derivation R F F) (f : σ → F)
    (hd : ∀ i j a, d i (d j a) = d j (d i a)) (l i j : σ) :
    d l (MitterLean.ω d f i j) + d i (MitterLean.ω d f j l) + d j (MitterLean.ω d f l i) = 0 := by
  unfold MitterLean.ω
  simp only [map_sub, hd l i, hd l j, hd i j]
  ring

/-- Abstract version of JSSC Lemma 2.13 (4) with `g = 1`:
`[D_i^2, h] = 2 (d_i h) D_i + d_i^2 h`. -/
theorem lie_D_sq_M {σ : Type*} (d : σ → Derivation R F F) (f : σ → F) (i : σ) (h : F) :
    ⁅MitterLean.D d f i ^ 2, MitterLean.M R h⁆ =
      (2 : R) • (MitterLean.M R (d i h) * MitterLean.D d f i) + MitterLean.M R (d i (d i h)) := by
  ext u
  simp only [sq, Ring.lie_def, MitterLean.D, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul, map_sub, map_add]
  have h2 : algebraMap R F 2 = 2 := map_ofNat (algebraMap R F) 2
  rw [Algebra.smul_def, h2]
  ring

/-- Abstract version of JSSC Lemma 2.13 (5) with `h = 1`:
`[D_i^2, D_j] = 2 ω_{ji} D_i + d_i ω_{ji}`. -/
theorem lie_D_sq_D {σ : Type*} (d : σ → Derivation R F F) (f : σ → F)
    (hd : ∀ i j a, d i (d j a) = d j (d i a)) (i j : σ) :
    ⁅MitterLean.D d f i ^ 2, MitterLean.D d f j⁆ =
      (2 : R) • (MitterLean.M R (MitterLean.ω d f j i) * MitterLean.D d f i) +
        MitterLean.M R (d i (MitterLean.ω d f j i)) := by
  ext u
  simp only [sq, Ring.lie_def, MitterLean.D, MitterLean.ω, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul, map_sub, map_add, hd i j]
  have h2 : algebraMap R F 2 = 2 := map_ofNat (algebraMap R F) 2
  rw [Algebra.smul_def, h2]
  ring

end BasicEndHelpers

section GeneralOperators

variable {R F σ : Type*} [Fintype σ] [Field R] [CharZero R] [CommRing F] [Algebra R F]
variable (d : σ → Derivation R F F) (f : σ → F) (η : F)

/-- DMZ operator `L₀ = (1/2) (∑_i D_i^2 - M η)` in `Module.End R F` for arbitrary `f_i, η ∈ F`
(not restricted to polynomials). -/
noncomputable def L₀ : Module.End R F :=
  (2⁻¹ : R) • ((∑ i : σ, MitterLean.D d f i ^ 2) - MitterLean.M R η)

/-- Abstract auxiliary formula `[L₀, φ] = ∑_i (d_i φ) D_i + (1/2) ∑_i d_i^2 φ`. -/
theorem lie_L₀_M (φ : F) :
    ⁅L₀ d f η, MitterLean.M R φ⁆ =
      (∑ i : σ, MitterLean.M R (d i φ) * MitterLean.D d f i) +
        (2⁻¹ : R) • MitterLean.M R (∑ i : σ, d i (d i φ)) := by
  unfold L₀
  rw [end_smul_lie, end_sub_lie, lie_M_M, sub_zero, end_sum_lie]
  simp_rw [lie_D_sq_M, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul]
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  rw [hinv, one_smul, M_sum]

/-- Abstract formula for `[L₀, D_j]` (JSSC Lemma 2.13 (0), (5)):
`[L₀, D_j] = ∑_i ω_{ji} D_i + (1/2) ∑_i d_i ω_{ji} + (1/2) d_j η`. -/
theorem lie_L₀_D (hd : ∀ i j a, d i (d j a) = d j (d i a)) (j : σ) :
    ⁅L₀ d f η, MitterLean.D d f j⁆ =
      (∑ i : σ, MitterLean.M R (MitterLean.ω d f j i) * MitterLean.D d f i) +
        (2⁻¹ : R) • MitterLean.M R (∑ i : σ, d i (MitterLean.ω d f j i)) +
        (2⁻¹ : R) • MitterLean.M R (d j η) := by
  unfold L₀
  rw [end_smul_lie, end_sub_lie, end_sum_lie]
  have hη : ⁅MitterLean.M R η, MitterLean.D d f j⁆ = -MitterLean.M R (d j η) := by
    rw [end_lie_skew, MitterLean.lie_D_M]
  rw [hη, sub_neg_eq_add]
  simp_rw [lie_D_sq_D d f hd _ j, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul]
  have hinv : (2⁻¹ : R) * (2 : R) = 1 := inv_mul_cancel₀ (by norm_num)
  rw [hinv, one_smul, M_sum]

end GeneralOperators

end MitterLean.AbstractDiffAlg
