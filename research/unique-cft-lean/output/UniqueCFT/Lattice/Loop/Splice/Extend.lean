module

public import UniqueCFT.Lattice.Loop.Splice.TipGrowth
public import UniqueCFT.Lattice.Loop.Splice.Thicken
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Add a finite family of moving disks away from the two contacts
and remove the original closed support disk. Filling in that circle
recovers an open representative with the required strict growth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

def extend (g : Bend) (r : ℝ) (i : Bool) (F : ℝ → Set ℂ) (ρ : ℝ) :=
  (tip g r i ∪ F ρ) \ closedBall 0 r

namespace Guard

variable {g : Bend} {r b ρ σ : ℝ} {z : ℂ} {i : Bool} {K O : Set ℂ}
    {F : ℝ → Set ℂ} (h : Guard g r b) (hf : Thickens K O r F)

theorem extend_out (hz : z ∈ extend g r i F ρ) : r < ‖z‖ :=
  lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hz.2)

include hf

theorem extend_open (g : Bend) (i : Bool) (ρ : ℝ) : IsOpen (extend g r i F ρ) :=
  ((open_tip g r i).union (hf.opened ρ)).sdiff isClosed_closedBall

include h

theorem extend_curve (i : Bool) (ρ : ℝ) :
    CurveCover (frontier (extend g r i F ρ)) := by
  rw [extend,union_sdiff_distrib]
  exact ((h.tip_curve i).union (hf.curve ρ)).mono
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))

theorem extend_grow (hp : 0 < ρ) (hq : ρ < σ)
    (hz : z ∈ closure (ball 0 r ∪ extend g r i F ρ)) :
    ((r+ρ)/(r+σ)) • z ∈ interior (closure (ball 0 r ∪ extend g r i F σ)) := by
  let k := (r+ρ)/(r+σ)
  have hr := h.reserve.pos
  have ht := hp.trans hq
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨div_pos (by positivity) (by positivity),
    (div_lt_one (by positivity)).mpr (add_lt_add_right hq _)⟩
  have hj : ball (0:ℂ) r ∪ (tip g r i ∪ F σ) ⊆ closure (ball 0 r ∪ extend g r i F σ) := by
    rw [closure_union,closure_ball _ hr.ne']
    intro y hy
    refine or_iff_not_imp_left.mpr fun hh => subset_closure ⟨?_,hh⟩
    exact hy.resolve_left fun hh' => hh (ball_subset_closedBall hh')
  apply interior_maximal hj (isOpen_ball.union ((open_tip g r i).union (hf.opened σ)))
  rw [closure_union] at hz
  rcases hz with hz|hz
  · have hn := mem_closedBall.mp (closure_ball_subset_closedBall hz)
    rw [dist_zero_right] at hn
    apply Or.inl
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk.1]
    exact (mul_le_mul_of_nonneg_left hn hk.1.le).trans_lt (mul_lt_of_lt_one_left hr hk.2)
  have hu : z ∈ closure (tip g r i ∪ F ρ) := closure_mono sdiff_subset hz
  rw [closure_union] at hu
  rcases hu with hu|hu
  · exact (h.tip_dilate hk hu).imp_right Or.inl
  exact Or.inr (Or.inr (hf.grow hp hq _ hu))

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
