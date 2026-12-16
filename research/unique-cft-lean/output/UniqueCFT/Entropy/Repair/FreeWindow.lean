module

public import UniqueCFT.Entropy.Repair.BentWindow

/-! The first share of the complement is bounded before the
truncation at the second endpoint is made. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc
open Geometry.Collar.Chart Geometry.RepairRadius
open BackPlace (anchor radius Controls)

variable {g : Bend} {β b ρ : ℝ} {z u v : ℂ}

def keep (g : Bend) (b ρ : ℝ) :=
  free g ρ ∩ (refuge g (small (1/1000)) (bentWidth (1/1000) b) ∩ ball 0 10)

theorem window_keep (h : Controls g β b ρ) : Window (keep g b ρ) := by
  have hm := (((active_window g).measurable.union (first_window g).measurable).union
    (last_window h).measurable).compl
  have ht : MeasurableSet (refuge g (small (1/1000)) (bentWidth (1/1000) b)) :=
    (behind_open _ _ _).measurableSet.union isClosed_sphere.measurableSet
  exact ⟨hm.inter (ht.inter measurableSet_ball),isBounded_ball.subset
    (inter_subset_right.trans inter_subset_right)⟩

end UniqueCFT.Entropy.Repair.Warp
end

