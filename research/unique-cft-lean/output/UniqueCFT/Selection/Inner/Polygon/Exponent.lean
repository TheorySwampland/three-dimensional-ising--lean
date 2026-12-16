module

public import UniqueCFT.Selection.Inner.Polygon.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A single polygon order controls the retained mask. Taking the
front length to be a power of ε makes both the short part and the
outside weight loss small, without a second integer rounding. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


/-- Relative arm length exponent used for the angular split. -/
def splitExponent (A : ℝ) := 1 / (16 * (A+2))

/-- Power gain for the masked unit arm. -/
def lossExponent (A γ : ℝ) := splitExponent A * (1-γ)

variable {K ρ Q A ε γ : ℝ} {n₀ : ℕ}

theorem splitExponent_pos (hA : 0 ≤ A) : 0 < splitExponent A := by
  unfold splitExponent
  positivity

theorem lossExponent_pos (hA : 0 ≤ A) (hγ : γ < 1) : 0 < lossExponent A γ :=
  mul_pos (splitExponent_pos hA) (sub_pos.mpr hγ)

theorem lossExponent_le (hA : 0 ≤ A) (hγ : 0 ≤ γ) : lossExponent A γ ≤ 1/2 := by
  refine (mul_le_of_le_one_right (splitExponent_pos hA).le (sub_le_self _ hγ)).trans ?_
  unfold splitExponent
  exact one_div_le_one_div_of_le two_pos (by linarith only [hA])

theorem splitLength_mem (hA : 0 ≤ A) (he : ε ∈ Ioc (0:ℝ) 1) :
    ε ^ splitExponent A ∈ Ioc (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos he.1 _, rpow_le_one he.1.le he.2 (splitExponent_pos hA).le⟩

theorem PolygonScale.far_loss (h : PolygonScale K ρ n₀ Q) (hA : 0 ≤ A) (hγ : 0 ≤ γ)
    (he : ε ∈ Ioc (0:ℝ) 1) :
    ε / PolygonScale.width A Q (ε ^ splitExponent A) ≤
      (2*Q) ^ (A+2) * ε ^ lossExponent A γ := by
  have hu := mul_le_mul_of_nonneg_left (h.inverse_width (splitLength_mem hA he) hA) he.1.le
  rw [← div_eq_mul_inv, mul_left_comm, ← rpow_mul he.1.le] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (mul_pos two_pos h.pos).le _))
  have he' : splitExponent A * (-(8:ℝ) * (A+2)) = -(1/2:ℝ) := by
    have hp : 0 < A+2 := by linarith only [hA]
    unfold splitExponent
    field_simp
    ring
  rw [he', show ε * ε ^ (-(1/2:ℝ)) = ε ^ (1/2:ℝ) by
    simpa only [rpow_one, show (1:ℝ) + -(1/2) = 1/2 by norm_num] using
      (rpow_add he.1 1 (-(1/2:ℝ))).symm]
  exact rpow_le_rpow_of_exponent_ge he.1 he.2 (lossExponent_le hA hγ)

end UniqueCFT.Selection.FiniteArm
end
