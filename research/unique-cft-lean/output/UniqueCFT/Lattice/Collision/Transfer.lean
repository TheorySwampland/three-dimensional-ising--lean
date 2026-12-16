module

public import UniqueCFT.Lattice.Collision.Boundary
public import UniqueCFT.Lattice.ExternalField.Critical
import Mathlib.Tactic.Linarith

/-!
# Moving a bounded prediction to a larger boundary

Project once on the inner shell before applying relative spin mixing.
This retains the local size of a product instead of the absolute moment
of its unconditioned factors. Even readings gain a full density ratio,
odd readings gain its square root.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit Mixing Contact
open scoped Classical

variable {D : Finset Site} {o : Site} {r R : ℕ} {F : Test D} {M c : ℝ}

private theorem average_odd {V : Type*} [Fintype V] (J : V → V → ℝ) (U : (V → Bool) → ℝ)
    (h : ∀ σ, U (fun i => !σ i) = -U σ) : DSS.average J 0 U = 0 := by
  have he (σ : V → Bool) : DSS.mass J 0 (DSS.flipEquiv σ) = DSS.mass J 0 σ := by
    simpa only [neg_zero, DSS.flipEquiv, Equiv.coe_fn_mk] using DSS.mass_flip J 0 σ
  unfold DSS.average
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  apply eq_zero_of_neg_eq
  conv_rhs => rw [← Equiv.sum_comp DSS.flipEquiv]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [he]
  change _ = DSS.mass J 0 σ * U (fun i => !σ i)
  rw [h, mul_neg]

theorem expectation_odd (h : ∀ σ, F (fun i => !σ i) = -F σ) : expectation D F = 0 :=
  average_odd _ _ h

private theorem transfer_gap (hR : r ≤ R) (hf : SpinLocal (inside D o r) F)
    (hb : ∀ σ, |predict D o r F σ| ≤ M) (hc : 0 ≤ c)
    (h : ∀ H, SpinLocal (outside D o R) H →
      |expectation D (fun σ => predict D o r F σ * H σ) -
        expectation D (predict D o r F) * expectation D H| ≤
        c * expectation D (fun σ => |predict D o r F σ|) * expectation D (fun σ => |H σ|))
    (σ : ↥D → Bool) : |predict D o R F σ - expectation D F| ≤ c * M := by
  have hgap := project_gap (coupling (graph D)) (surface D o R) (predict D o r F)
    (fun H hh => h H (hh.mono (surface_subset_outside D o R))) σ
  have he : predict D o R (predict D o r F) = predict D o R F :=
    predict_tower hf ((surface_subset_outside D o R).trans (outside_anti D o r hR))
  have hav : expectation D (predict D o r F) = expectation D F :=
    average_project _ _ _
  change |predict D o R (predict D o r F) σ - expectation D (predict D o r F)| ≤ _ at hgap
  rw [he, hav] at hgap
  refine hgap.trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (le_abs_self _).trans (average_bounded _ _ fun τ => ?_)
  rw [abs_abs]
  exact hb τ

/-- Uniform finite estimates of both transfers and of the elementary
spin and difference predictions. -/
structure Transfer (ν : CriticalState) where
  b : ℕ
  large : 2 ≤ b
  C : ℝ
  positive : 0 < C
  A : ℝ
  arm_pos : 0 < A
  center : CenterBound ν A
  step : CenterStepBound ν A
  even : ∀ {D : Finset Site} {o : Site} {r R : ℕ} {F : Test D} {M : ℝ},
    0 < r → b * r ≤ R → SpinLocal (inside D o r) F →
    (∀ σ, F (fun i => !σ i) = F σ) → (∀ σ, |predict D o r F σ| ≤ M) →
    ∀ σ, |predict D o R F σ - expectation D F| ≤ C * (density ν R / density ν r) * M
  odd : ∀ {D : Finset Site} {o : Site} {r R : ℕ} {F : Test D} {M : ℝ},
    0 < r → b * r ≤ R → SpinLocal (inside D o r) F →
    (∀ σ, F (fun i => !σ i) = -F σ) → (∀ σ, |predict D o r F σ| ≤ M) →
    ∀ σ, |predict D o R F σ| ≤ C * Real.sqrt (density ν R / density ν r) * M

theorem transfer_exists (ν : CriticalState) : Nonempty (Transfer ν) := by
  obtain ⟨A, hA, hcenter, hstep⟩ := exists_project_bound ν
  obtain ⟨a, C, ha, hC, he⟩ := exists_even_relative ν
  obtain ⟨b, L, hb, hL, ho⟩ := exists_exterior_crossRatio ν
  refine ⟨max a b, ha.trans (le_max_left _ _), max C L, hC.trans_le (le_max_left _ _),
    A, hA, hcenter, hstep, ?_, ?_⟩
  · intro D o r R F M hr hR hf hflip hbound σ
    have har := (Nat.mul_le_mul_right r (le_max_left a b)).trans hR
    have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < a)).trans har
    have hx := density_pos ν (hr.trans_le hrR)
    have hy := density_pos ν hr
    have hm := (abs_nonneg _).trans (hbound σ)
    refine (transfer_gap (c := C * (density ν R / density ν r)) hrR hf hbound
      (by positivity) ?_ σ).trans ?_
    · intro H hH
      exact he D o r R hr har _ H (predict_local _ _ _ _) hH
        (project_even _ _ _ hflip)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hm
  · intro D o r R F M hr hR hf hflip hbound σ
    have hbr := (Nat.mul_le_mul_right r (le_max_right a b)).trans hR
    have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < b)).trans hbr
    have hm := (abs_nonneg _).trans (hbound σ)
    have hratio := ho D o r R hr hbr (inside D o r) (outside D o R)
      (fun _ h => mem_inside.mp h) (fun _ h => mem_outside.mp h) 0
    have hg := transfer_gap (c := L * Real.sqrt (density ν R / density ν r))
      hrR hf hbound (by positivity) (fun H hH => by
        have hx := covariance_of_crossRatio hratio (le_add_of_nonneg_right (by positivity))
          (predict_local _ _ _ F) hH
        rw [add_sub_cancel_left] at hx
        exact hx) σ
    rw [expectation_odd hflip, sub_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hm)

end UniqueCFT.Lattice.Collision
end
