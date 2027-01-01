module

public import MitterLean.Operators.PolyWeyl
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

/-! # Weighted degree bounds for the degree constraint -/

namespace MitterLean.CorankOneConstantCurvature

open MvPolynomial

noncomputable section

/-! ## Weighted degree bounds -/

section Weighted

variable {σ : Type*}

/-- Every monomial of `p` has `w`-weight at most `d`. -/
def WLe (w : σ → ℕ) (d : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∀ m : σ →₀ ℕ, p.coeff m ≠ 0 → Finsupp.weight w m ≤ d

variable {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ ℝ}

theorem WLe.mono (hp : WLe w d p) (hde : d ≤ e) : WLe w e p :=
  fun m hm => (hp m hm).trans hde

theorem WLe.zero : WLe w d (0 : MvPolynomial σ ℝ) := fun m hm => by simp at hm

theorem WLe.add (hp : WLe w d p) (hq : WLe w d q) : WLe w d (p + q) := by
  intro m hm
  have hadd : (p + q).coeff m = p.coeff m + q.coeff m := rfl
  rw [hadd] at hm
  by_cases h : p.coeff m = 0
  · exact hq m (by simpa [h] using hm)
  · exact hp m h

theorem WLe.neg (hp : WLe w d p) : WLe w d (-p) := by
  intro m hm
  exact hp m (by simpa using hm)

theorem WLe.sub (hp : WLe w d p) (hq : WLe w d q) : WLe w d (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem WLe.sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ ℝ)
    (h : ∀ i ∈ s, WLe w d (g i)) : WLe w d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WLe.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem WLe.smul (c : ℝ) (hp : WLe w d p) : WLe w d (c • p) := by
  intro m hm
  rw [coeff_smul, smul_eq_mul] at hm
  exact hp m (right_ne_zero_of_mul hm)

theorem WLe.mul (hp : WLe w d p) (hq : WLe w e q) : WLe w (d + e) (p * q) := by
  classical
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hx
  rw [← hx, map_add]
  exact add_le_add (hp _ (left_ne_zero_of_mul hne)) (hq _ (right_ne_zero_of_mul hne))

theorem WLe.pderiv (i : σ) (hp : WLe w d p) : WLe w d (MvPolynomial.pderiv i p) := by
  classical
  intro m hm
  rw [coeff_pderiv] at hm
  have h := hp _ (left_ne_zero_of_mul hm)
  rw [map_add] at h
  exact (Nat.le_add_right _ _).trans h

/-- A derivative in a direction of weight one lowers the bound. -/
theorem WLe.pderiv_pred (i : σ) (hi : w i = 1) (hp : WLe w d p) :
    WLe w (d - 1) (MvPolynomial.pderiv i p) := by
  classical
  intro m hm
  rw [coeff_pderiv] at hm
  have h := hp _ (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, hi] at h
  simp only [smul_eq_mul, mul_one] at h
  omega

theorem exists_wle (w : σ → ℕ) (p : MvPolynomial σ ℝ) : ∃ N, WLe w N p :=
  ⟨p.support.sup (Finsupp.weight w), fun _ hm => Finset.le_sup (mem_support_iff.mpr hm)⟩

theorem weight_one (m : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => 1) m = m.sum fun _ e => e := by
  simp [Finsupp.weight_apply]

theorem wle_one_iff : WLe (fun _ : σ => 1) d p ↔ p.totalDegree ≤ d := by
  constructor
  · intro h
    unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    rw [← weight_one]
    exact h m (mem_support_iff.mp hm)
  · intro h m hm
    rw [weight_one]
    exact (le_totalDegree (mem_support_iff.mpr hm)).trans h

end Weighted

end

end MitterLean.CorankOneConstantCurvature
