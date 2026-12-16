module

public import UniqueCFT.Analysis.OddsCovariance
public import UniqueCFT.Lattice.Mixing.Test
import Mathlib.Tactic.Linarith

/-!
# Finite Ising mixing from a two-block comparison

Everything in this module holds at arbitrary real external field.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {g : V → ℝ}
  {S T : Finset V} {C : ℝ} {F H : (V → Bool) → ℝ}

/-- Relative covariance with first moments under the original Gibbs law. -/
theorem covariance_of_crossRatio (h : CrossRatioBound (blockWeight J g S T) C)
    (hc : 1 ≤ C) (lF : SpinLocal S F) (lH : SpinLocal T H) :
    |DSS.average J g (fun σ => F σ * H σ) - DSS.average J g F * DSS.average J g H| ≤
      (C - 1) * DSS.average J g (fun σ => |F σ|) * DSS.average J g (fun σ => |H σ|) := by
  obtain ⟨f, rfl⟩ := lF.exists_test
  obtain ⟨k, rfl⟩ := lH.exists_test
  have he := h.covariance (blockWeight_nonneg J g S T) hc f k
  rw [blockWeight_test J g S T (fun a b => f a * k b), blockWeight_total,
    blockWeight_left, blockWeight_right, blockWeight_left J g S T (fun a => |f a|),
    blockWeight_right J g S T (fun b => |k b|)] at he
  exact he

/-- Nonnegative local tests include likelihood ratios and event indicators. -/
theorem average_mul_le_of_crossRatio (h : CrossRatioBound (blockWeight J g S T) C)
    (hc : 1 ≤ C) (lF : SpinLocal S F) (lH : SpinLocal T H)
    (hF : ∀ σ, 0 ≤ F σ) (hH : ∀ σ, 0 ≤ H σ) :
    DSS.average J g (fun σ => F σ * H σ) ≤ C * DSS.average J g F * DSS.average J g H := by
  have he := (abs_le.mp (covariance_of_crossRatio h hc lF lH)).2
  simp only [abs_of_nonneg (hF _), abs_of_nonneg (hH _)] at he
  linarith only [he]

lemma average_abs_nonneg (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) :
    0 ≤ DSS.average J g (fun σ => |F σ|) :=
  div_nonneg (Finset.sum_nonneg fun σ _ =>
    mul_nonneg (DSS.mass_pos J g σ).le (abs_nonneg _)) (DSS.part_pos J g).le

lemma abs_average_le (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) :
    |DSS.average J g F| ≤ DSS.average J g (fun σ => |F σ|) := by
  unfold DSS.average
  rw [abs_div, abs_of_pos (DSS.part_pos J g)]
  apply div_le_div_of_nonneg_right _ (DSS.part_pos J g).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [abs_mul, abs_of_pos (DSS.mass_pos J g σ)]

end UniqueCFT.Mixing

end
