module

public import UniqueCFT.Lattice.Loop.ContactSmoothMove
public import UniqueCFT.Lattice.Loop.ContactReverseInset
public import UniqueCFT.Lattice.Curve.RegionGroup
import Mathlib.Tactic.Linarith

/-! At every radius the support is dense in the collar minus the
central obstacle. Under the chosen change of units the outer collar
grows strictly and the central obstacle shrinks strictly. The entire
axial section of the old support enters an open disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Tight

variable {m L ρ u v k : ℝ} {o : Bool} {z : ℂ}

theorem inner_shape (hρ : 0 < ρ) (m L : ℝ) (o : Bool) :
    shape m L ρ o ∅ = innerBase m L ρ o := by
  refine Subset.antisymm ?_ (fun _ hz => base_shape hρ hz)
  intro z hz
  have hx : |side m z| < ρ/2 := abs_lt.mpr
    ⟨neg_lt.mp (show -side m z < ρ/2 by simpa [orient,width] using hz.1 true),
      by simpa [orient,width] using hz.1 false⟩
  have he := into_raw hz hx.ne
  simpa only [raw,notMem_empty,iUnion_of_empty,iUnion_empty,union_empty] using he

namespace Size
variable (s : Size L ρ u)

theorem support_out (hz : z ∈ closure (s.smoothLine m o).support) :
    z ∉ innerBase m L ρ o := by
  refine closure_minimal ?_ (base_inner_open m L ρ o).isClosed_compl hz
  intro w hw
  rcases hw with (h|h)|h
  · exact disjoint_left.mp (inner_disjoint _ _ _ _ false) h.1
  · exact disjoint_left.mp (inner_disjoint _ _ _ _ true) h.1
  exact fun he => h.1 (subset_closure (Or.inl (Or.inr he)))

theorem support_dense (m : ℝ) (o : Bool) :
    room m L ρ u o \ closure (innerBase m L ρ o) ⊆
      interior (closure (s.smoothLine m o).support) := by
  have ho := (room_open m L ρ u o).sdiff
    (isClosed_closure (s := innerBase m L ρ o))
  apply ho.subset_interior_iff.mpr
  apply subset_closure.trans
  apply (closure_without_seam ho (tightWhole_cover s.range s.pos s.small o)).trans
  apply closure_mono
  intro w hw
  by_cases hh : w ∈ closure (tightWhole m L ρ o)
  · have hi : w ∈ tightWhole m L ρ o :=
      interior_subset (by_contra fun hn => hw.2 ⟨hh,hn⟩)
    rcases hi with (h|h)|h
    · exact Or.inl (Or.inl h)
    · exact (hw.1.2 (subset_closure h)).elim
    exact Or.inl (Or.inr h)
  exact Or.inr ⟨hh,fun h => h hw.1.1⟩

theorem axis_joint (hz : z ∈ closure (s.smoothLine m o).support) (hx : side m z = 0) :
    z ∈ closure (joint m L ρ u o) := by
  have h := closure_mono (fun _ => s.smooth_support (m := m) (o := o)) hz
  rw [room,closure_union] at h
  rcases h with h|h
  · have hh := (core_close h).2
    rw [depth_small (by rw [hx,abs_zero]; linarith only [s.rad] : |side m z| ≤ 2*u)] at hh
    have hi : ∃ b, high m L ρ o b z ≤ radius L ρ b := by
      by_contra! hn
      have hl : L < height m o z := hn false
      have hu : 10*ρ < L+12*ρ-height m o z := hn true
      apply s.support_out hz
      refine ⟨by rw [hx,abs_zero]; exact half_pos s.pos,?_,?_,?_⟩
      · exact abs_lt.mpr (by constructor <;> linarith only [hl,hu,s.pos])
      · rw [hx,zero_pow (by decide : 2 ≠ 0),zero_add]
        exact pow_lt_pow_left₀ hl (by linarith only [s.range.1]) (by decide : 2 ≠ 0)
      rw [hx,zero_pow (by decide : 2 ≠ 0),zero_add,sub_sq_comm]
      exact pow_lt_pow_left₀ hu (by linarith only [s.pos]) (by decide : 2 ≠ 0)
    obtain ⟨b,hb⟩ := hi
    refine closure_mono (fun _ => base_joint (b := b)) ?_
    rw [base_eq,closure_ball _ s.rad.ne',mem_closedBall]
    have he : dist z (center m L ρ u o b) = ‖localFrame m L ρ u o b z‖ := by
      have hi : Isometry (localFrame m L ρ u o b) := frame_isometry _ _
      rw [← hi.dist_eq]
      simp only [localFrame,center,outerFrame,frame,LinearIsometryEquiv.apply_symm_apply,
        sub_self,dist_zero_right]
    rw [he,← sq_le_sq₀ (norm_nonneg _) s.rad.le,frame_sq,hx,zero_pow (by decide : 2 ≠ 0),
      zero_add,← sq_abs,sq_le_sq₀ (abs_nonneg _) s.rad.le]
    rw [offset_eq m L ρ o b] at hh
    exact abs_le.mpr (by constructor <;> linarith only [hb,(abs_le.mp hh).1,s.rad])
  exact h

theorem moved_support (t : Size L ρ v) (g : Grow ρ u v k)
    (hz : z ∈ closure (s.smoothLine m o).support) :
    move m L ρ o k z ∈ interior (closure (t.smoothLine m o).support) := by
  apply t.support_dense
  refine ⟨g.room_inside s.rad (closure_mono (fun _ => s.smooth_support) hz),?_⟩
  rw [← inner_shape s.pos]
  intro h
  have hg := shape_move s m o ∅ (inv_lt_one_of_one_lt₀ g.expands) (inv_pos.mpr g.pos) h
  rw [← move_eq,move,move,add_sub_cancel_right,inv_smul_smul₀ g.pos.ne',
    sub_add_cancel,inner_shape s.pos] at hg
  exact s.support_out hz hg

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
