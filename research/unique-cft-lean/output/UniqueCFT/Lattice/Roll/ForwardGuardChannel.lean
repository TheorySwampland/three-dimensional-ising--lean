module

public import UniqueCFT.Lattice.Roll.ForwardGuard
import Mathlib.Tactic.Linarith

/-! After the deep opening, the two halves reconstruct the entire
punctured disk up to the aperture circle and the two terminal circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Narrow Entropy.Sweep.Curve

variable {η ρ : ℝ} {i : Bool} {U V : Set ℂ} {z : ℂ} (q : Twin η ρ U V)

def openedDisk (η ρ : ℝ) := ball (0:ℂ) 1 \ closure (interior (hole η ρ))

def both (η ρ : ℝ) (i : Bool) := guardBase η ρ i ∪ guardRest η ρ i

theorem openedDisk_open (η ρ : ℝ) : IsOpen (openedDisk η ρ) :=
  isOpen_ball.sdiff isClosed_closure

theorem both_open (η ρ : ℝ) (i : Bool) : IsOpen (both η ρ i) :=
  (guardBase_open _ _ _).union (guardRest_open _ _ _)

theorem both_outside (η ρ : ℝ) (i : Bool) : Disjoint (both η ρ i) (hole η ρ) := by
  refine disjoint_left.mpr fun z hz hh => ?_
  rcases hz with (h|h)|h
  · exact hh.2 h
  · exact h.1.2 (ball_subset_closedBall hh.1)
  exact h.1.1.2 (ball_subset_closedBall hh.1)

include q

theorem both_inside (i : Bool) : both η ρ i ⊆ openedDisk η ρ := by
  have hx : closure (interior (hole η ρ)) ⊆ (both η ρ i)ᶜ :=
    closure_minimal (interior_subset.trans (disjoint_left.mp (both_outside η ρ i).symm))
      (both_open _ _ _).isClosed_compl
  have hd : both η ρ i ⊆ ball 0 1 :=
    union_subset (guardBase_inside ⟨q.pos,q.small⟩) (guardRest_inside _ _ _)
  exact fun _ hz => ⟨hd hz,fun hh => hx hh hz⟩

theorem opening_seam (i : Bool) :
    CurveCover (openedDisk η ρ \ both η ρ i) := by
  apply ((joint_curve η ρ).union (CurveCover.sphere (0:ℂ) (1-ρ/2))).mono
  rintro z ⟨hz,hn⟩
  have he : z ∉ joint η ρ := fun h => hn (Or.inl (Or.inl h))
  by_cases hj : z ∈ closure (joint η ρ)
  · exact Or.inl ⟨hj,fun h => he (interior_subset h)⟩
  have hl : 1-ρ/2 ≤ ‖z‖ := by
    refine le_of_not_gt fun hh => hz.2 (subset_closure ?_)
    have ht : ball (0:ℂ) (1-ρ/2) \ closure (joint η ρ) ⊆ hole η ρ :=
      sdiff_subset_sdiff_right subset_closure
    exact interior_maximal ht (isOpen_ball.sdiff isClosed_closure)
      ⟨mem_ball_zero_iff.mpr hh,hj⟩
  rcases hl.eq_or_lt with ha|ha
  · exact Or.inr (mem_sphere.mpr (by rwa [dist_zero_right,eq_comm]))
  have hu : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hw : z ∈ ball (0:ℂ) 1 \ closedBall 0 (1-ρ/2) :=
    ⟨hz.1,fun h => ha.not_ge (mem_closedBall_zero_iff.mp h)⟩
  have hs : orient i (bent η z) ≠ 0 := by
    intro hs
    have hx : bent η z = 0 := by
      cases i <;> simpa only [orient,Bool.false_eq_true,ite_false,ite_true,neg_eq_zero] using hs
    exact he (on_axis q.tilt ⟨q.pos,q.small⟩ ha hu hx)
  refine False.elim (hn ?_)
  rcases hs.lt_or_gt with h|h
  · exact Or.inr ⟨⟨hw,by rw [mem_ofPred_eq,orient_not,neg_pos]; exact h⟩,hj⟩
  exact Or.inl (Or.inr ⟨hw,h⟩)

end UniqueCFT.Geometry.Roll.Twin
end
