module

public import StressTensor.Experiment.Basic
public import StressTensor.Ward.Domination
public import UniqueCFT.Lattice.Report.Response.Block.Window
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed magnetic majorant for all small translations, including
the first-order translation error. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Perturb

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Report.Response.Block (slope test_lipschitz)
open scoped Topology

variable {f : RealTest} {d : Point 2}

theorem shift_difference (f : RealTest) (x d : Point 2) :
    |shift d f x - f x| ≤ (slope f : ℝ) * ‖d‖ := by
  rw [shift_apply, ← Real.dist_eq]
  simpa only [dist_eq_norm, add_sub_cancel_left] using (test_lipschitz f).dist_le_mul (x+d) x

theorem shift_support (hf : HasCompactSupport ⇑f) :
    ∃ R : ℝ, 0 < R ∧ ∀ d : Point 2, ‖d‖ ≤ 1 → ∀ x : Point 2, R < ‖x‖ →
      shift d f x = 0 ∧ f x = 0 := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.exists_norm_le
  refine ⟨|r|+1, by positivity, fun d hd x hx => ?_⟩
  have h (w) (hw : r < ‖w‖) : f w = 0 := by_contra fun hn => hw.not_ge (hr w (subset_tsupport _ hn))
  rw [shift_apply]
  have hu : ‖x‖ ≤ ‖x+d‖ + ‖d‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (x+d) d
  exact ⟨h _ (by linarith [le_abs_self r]), h _ (by linarith [le_abs_self r])⟩

theorem envelope (hf : HasCompactSupport ⇑f) :
    ∃ χ : RealTest, ∀ d : Point 2, ‖d‖ ≤ 1 → ∀ x,
      |shift d f x| ≤ χ x ∧ |f x| ≤ χ x ∧ |shift d f x - f x| ≤ ‖d‖ * χ x := by
  obtain ⟨R, hR, hs⟩ := shift_support hf
  let b : ContDiffBump (0 : Point 2) := ⟨R, R+1, hR, lt_add_one _⟩
  let C := max (SchwartzMap.seminorm ℝ 0 0 f) (slope f : ℝ)
  let χ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨C • χ, fun d hd x => ?_⟩
  have he : (C • χ) x = C * b x := rfl
  rw [he]
  by_cases hx : ‖x‖ ≤ R
  · rw [b.one_of_mem_closedBall (mem_closedBall.mpr (by rwa [dist_zero_right])), mul_one]
    have h (y) : |f y| ≤ C :=
      (SchwartzMap.norm_le_seminorm ℝ f y).trans (le_max_left _ _)
    refine ⟨by rw [shift_apply]; exact h _, h x, ?_⟩
    rw [mul_comm]
    exact (shift_difference f x d).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨he₁, he₂⟩ := hs d hd x (lt_of_not_ge hx)
  have hc : 0 ≤ C * b x :=
    mul_nonneg (le_max_of_le_right (slope f).coe_nonneg) b.nonneg
  simp only [he₁, he₂, sub_self, abs_zero]
  exact ⟨hc, hc, mul_nonneg (norm_nonneg _) hc⟩

end StressTensor.Experiment.Perturb
end
