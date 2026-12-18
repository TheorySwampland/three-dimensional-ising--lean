module

public import StressTensor.Local.Activate.Score
import UniqueCFT.Lattice.Report.Response.PredictionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An unconditional finite-volume estimate for a full score. This estimate
also works for arbitrary coefficients. It retains the volume factor, so it
is separate from the scale-uniform estimate used for a whole column. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Activate

open QFTModel.Ising3D QFTInfra.Foundation StressTensor.Affine
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation UniqueCFT.Overlap
open UniqueCFT.Report.Response (spin_abs)

private theorem central (d : Fin 3) (σ : SpinConfiguration) (i : Site) :
    |Ward.spinDifference 1 d σ i| ≤ 1 := by
  rw [Ward.spinDifference, abs_div, mul_one, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_one (by norm_num : (0:ℝ)<2)).mpr
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  have ha (x : Site) : |spinValue σ x| = 1 := spin_abs σ x
  rw [abs_neg, ha, ha]
  norm_num

private theorem change_bound {u : Site → Point 2} {i : Site} {B : ℝ} (σ : SpinConfiguration)
    (h : ∀ d, |u i d| ≤ B) : |change u 0 σ i| ≤ 3*B := by
  rw [change, Pi.zero_apply, zero_mul, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B) ?_).trans_eq (by simp)
  intro d _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (central d σ i)).trans (h d)

theorem coarse (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (u : Site → Point 2)
    {A B : ℝ} (ha : ∀ i ∈ D, (b i)^2 ≤ A) (hu : ∀ i ∈ D, ∀ d, |u i d| ≤ B) :
    L2Bound (reportLaw (prior ν D) (signal D b)) (Affine.score ν D b u 0)
      (Real.sqrt (D.card * (A * (3*B)^2))) := by
  refine score_l2_of_norm _ _ (direction D b u 0) (prior_nonneg ν D) (prior_total ν D)
    (Real.sqrt_nonneg _) ?_
  intro ω
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine (Finset.sum_le_sum (g := fun _ => A * (3*B)^2) ?_).trans_eq (by simp)
  intro i _
  rw [Real.norm_eq_abs, sq_abs]
  let σ := UniqueCFT.Mixing.extendSpin (stencil D) ω
  change (b i.val * change u 0 σ i.val)^2 ≤ _
  rw [mul_pow]
  have h := change_bound σ (hu i.val i.property)
  exact mul_le_mul (ha i.val i.property) (sq_le_sq.mpr (h.trans (le_abs_self _)))
    (sq_nonneg _) ((sq_nonneg _).trans (ha i.val i.property))

end StressTensor.Local.Activate
end
