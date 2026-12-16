module

public import UniqueCFT.Analysis.Rigidity.Ward.VectorField
public import UniqueCFT.Analysis.Rigidity.Profile.OuterFlux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit sup norm bound for the conformal velocity and the
resulting outer boundary estimate for the Ward integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward.Velocity

open MeasureTheory
open Profile (Config Grid extend exterior kernel Scheme Cutoff separation)

theorem dot_norm (x y : Position) : ‖x ⬝ᵥ y‖ ≤ 3 * ‖x‖ * ‖y‖ := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖x‖ * ‖y‖) fun i _ => ?_).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  norm_num
  ring

def growth (Y : Velocity) : ℝ := ‖Y.a‖ + 9 * ‖Y.b‖

theorem growth_nonneg (Y : Velocity) : 0 ≤ Y.growth := by unfold growth; positivity

theorem field_growth (Y : Velocity) (x : Position) (hx : 1 ≤ ‖x‖) :
    ‖Y.field x‖ ≤ Y.growth * ‖x‖^2 := by
  have hs : ‖Y.scale x‖ ≤ ‖Y.a‖ * ‖x‖ + 2 * (3 * ‖Y.b‖ * ‖x‖) := by
    refine (norm_sub_le _ _).trans (add_le_add (le_mul_of_one_le_right (norm_nonneg _) hx) ?_)
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (dot_norm Y.b x) zero_le_two
  unfold field
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (dot_norm x x) (norm_nonneg Y.b))).trans_eq ?_
  unfold growth
  ring

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ}
    {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}
    {χ ζ : Position → ℝ} {r s c : ℝ}

theorem outer_bound (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (Y : Velocity) (x : Config ι) (ε S K : ℝ),
      0 < ε → 1 ≤ S → 0 ≤ K →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (separation ι).val x →
      (∀ z, S < ‖z‖ → ‖kernel b C f (extend x z)‖ ≤ K / ‖z‖^(4+c)) →
      let g := fun z => fderiv ℝ ζ (S⁻¹ • z) (S⁻¹ • Y.field z) •
        exterior χ x ε z • kernel b C f (extend x z)
      Integrable g ∧ ‖∫ z, g z‖ ≤ J * Y.growth * K / S^c := by
  obtain ⟨J,hJ,hj⟩ := h.outer_flux hχ hζ hc
  exact ⟨J,hJ,fun Y x ε S K he hs hk hv hx ht =>
    hj x ε S K _ Y.field he (zero_lt_one.trans_le hs) hk Y.growth_nonneg hv hx Y.field_continuous ht
      (fun z hz => Y.field_growth z (hs.trans hz.le))⟩

end UniqueCFT.Rigidity.Ward.Velocity
end
