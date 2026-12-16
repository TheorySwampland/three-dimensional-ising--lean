module

public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common second-order remainder bound for Banach-valued holomorphic
functions on a disk. No regularity in an auxiliary index is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Metric Set Complex
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {z w u : ℂ} {R C : ℝ}

/-- The first Schwarz estimate controls the divided difference, the
second controls its variation from its value at the center. -/
theorem slope_distance (hr : 0 < R) (hf : DifferentiableOn ℂ f (ball z R))
    (hb : ∀ a ∈ ball z R, ‖f a‖ ≤ C)
    (hw : w ∈ ball z R) (hu : u ∈ ball z R) (hw' : w ≠ z) (hu' : u ≠ z) :
    ‖slope f z w - slope f z u‖ ≤
      ((2 * (2*C / R)) / R) * (dist w z + dist u z) := by
  have h1 : MapsTo f (ball z R) (closedBall (f z) (2*C)) := by
    intro a ha
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hb a ha) (hb z (mem_ball_self hr)))
  have h2 (a : ℂ) (ha : a ∈ ball z R) : ‖dslope f z a‖ ≤ 2*C/R :=
    norm_dslope_le_div_of_mapsTo_ball hf h1 ha
  have h3 : MapsTo (dslope f z) (ball z R) (closedBall (dslope f z z) (2*(2*C/R))) := by
    intro a ha
    apply mem_closedBall.mpr
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (h2 a ha) (h2 z (mem_ball_self hr)))
  have hd := (differentiableOn_dslope (ball_mem_nhds z hr)).mpr hf
  rw [← dslope_of_ne f hw', ← dslope_of_ne f hu', ← dist_eq_norm, mul_add]
  exact (dist_triangle_right _ _ (dslope f z z)).trans
    (add_le_add (dist_le_div_mul_dist_of_mapsTo_ball hd h3 hw)
      (dist_le_div_mul_dist_of_mapsTo_ball hd h3 hu))

end UniqueCFT.Modular.Bisognano
end
