module

public import UniqueCFT.Lattice.Roll.ForwardWindow
public import UniqueCFT.Entropy.Roll.ForwardMask
import Mathlib.Tactic.Linarith

/-! The comparison wing extends all the way to the outer bounding
circle. Shrinking the free terminal radius leaves room for the same
opening on the enlarged wing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Entropy.Sweep

variable {η ρ σ : ℝ} {U V : Set ℂ}

theorem Twin.enlarge (p : Twin η ρ U V) (hv : IsOpen V) :
    V ⊆ skirt η ρ := by
  have hh : V ⊆ closedBall 0 16 := fun _ hz => mem_closedBall_zero_iff.mpr (p.second _ hz).2
  have hl := interior_maximal hh hv
  rw [interior_closedBall _ (by norm_num : (16:ℝ) ≠ 0)] at hl
  have hd : closedBall (0:ℂ) 1 ⊆ Vᶜ := by
    rw [← closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    exact closure_minimal (disjoint_left.mp p.right.symm) hv.isClosed_compl
  intro z hz
  refine ⟨⟨hl hz,?_⟩,fun h => hd h hz⟩
  change bent η z < -ρ
  linarith only [(p.second _ hz).1,p.pos]

theorem Twin.with_skirt (p : Twin η ρ U V) (hs : σ ∈ Ioc 0 (1/2000000))
    (ht : 2*σ ≤ ρ) : Twin η σ U (skirt η ρ) := by
  refine ⟨p.tilt,hs.1,hs.2,?_,?_,p.left,?_⟩
  · exact fun z hz => ⟨by linarith only [ht,p.pos,(p.first z hz).1],(p.first z hz).2⟩
  · intro z hz
    have hh : bent η z < -ρ := hz.1.2
    exact ⟨by linarith only [ht,hh],(mem_ball_zero_iff.mp hz.1.1).le⟩
  exact disjoint_left.mpr fun _ hz he => hz.2 (ball_subset_closedBall he)

theorem mask_bounded (η ρ : ℝ) : Bornology.IsBounded (mask η ρ) :=
  isBounded_ball.subset inter_subset_left

theorem skirt_bounded (η ρ : ℝ) : Bornology.IsBounded (skirt η ρ) :=
  (mask_bounded η ρ).subset sdiff_subset

theorem skirt_curve (hη : |η| ≤ 1/8) (ρ : ℝ) :
    Narrow.CurveCover (frontier (skirt η ρ)) := by
  refine Narrow.CurveCover.frontier_diff ?_ closed_disk_curve
  refine ((((Narrow.CurveCover.sphere 0 16).mono frontier_ball_subset_sphere).union
    (bent_line hη (-ρ))).mono ?_)
  intro z hz
  rcases frontier_inter_subset (ball (0:ℂ) 16) {w | bent η w < -ρ} hz with ha|hb
  · exact Or.inl ha.1
  exact Or.inr ⟨frontier_lt_subset_eq (bent_continuous η) continuous_const hb.2,
    (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hb.1)).trans (by norm_num)⟩

end UniqueCFT.Geometry.Roll
end
