module

public import UniqueCFT.Lattice.Loop.Splice.Closing
public import UniqueCFT.Lattice.Loop.Splice.WallFlex
public import UniqueCFT.Lattice.Loop.Splice.WallAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The complete support grows after rescaling. The pads take
care of axial points, and the two moving levels push every other
retained state into the interior of the next closed window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Wall

open Set Metric Anchor Curve LineCut
open Geometry.Collar.Band (levels lowCut highCut levels_order)

variable {g : Anchor.Bend} {r b L ρ σ δ δ' a : ℝ} {z : ℂ} {i : Bool} {s : State}
    (w : Wall g r b L ρ δ) (W : Wall g r b L σ δ')

private theorem support_floor (hz : z ∈ w.rail.wing i) : r-ρ < ‖z‖ := by
  rcases hz.1 with he|he
  · have hn : z ∉ ball (0:ℂ) r :=
      he.elim (fun h => disjoint_left.mp w.windows.base_left.symm h)
        (fun h => disjoint_left.mp w.windows.base_right.symm h)
    rw [mem_ball,dist_zero_right,not_lt] at hn
    linarith only [hn,w.base.radius]
  exact lt_of_not_ge fun hn => he.2 ⟨by rwa [mem_closedBall,dist_zero_right],
    fun hj => hz.2.1 (w.joint_eq.symm ▸ hj)⟩

private theorem grow_source (H : w.rail.Bend (lowCut ρ) (highCut a ρ))
    (hz : z ∈ closure (s.area (w.rail.flex H).gate.inner)) :
    (s.joint = true ∧ z ∈ closure (pair r ρ)) ∨
    ∃ i, z ∈ closure (w.U ∪ w.V ∪ ball (0:ℂ) r) ∧ r-ρ ≤ ‖z‖ ∧
      (s.part i).broad (lowCut ρ) (highCut a ρ) (orient i (line r z)) := by
  have he (i : Bool) (hi : z ∈ closure ((s.part i).area (w.rail.flex H).gate.inner i)) :
      z ∈ closure (w.U ∪ w.V ∪ ball (0:ℂ) r) ∧ r-ρ ≤ ‖z‖ ∧
        (s.part i).broad (lowCut ρ) (highCut a ρ) (orient i (line r z)) := by
    obtain ⟨hu,ht⟩ := H.area_upper hi
    refine ⟨closure_mono (s := w.rail.support) (fun _ h => h.imp_right (fun hh => hh.1)) hu,?_,ht⟩
    exact closure_minimal (fun _ h => (w.support_floor (interior_subset (H.broad h).1)).le)
      (isClosed_le continuous_const continuous_norm) hi
  rw [State.area,closure_union,closure_union] at hz
  rcases hz with (hz|hz)|hz
  · split at hz
    · next hj =>
      rw [← w.joint_eq]
      exact Or.inl ⟨hj,closure_mono (w.rail.flex H).gate.inner_joint_subset hz⟩
    simp at hz
  · exact Or.inr ⟨false,he false hz⟩
  exact Or.inr ⟨true,he true hz⟩

private theorem support_inner (hz : z ∈ interior (closure (w.U ∪ w.V ∪ ball (0:ℂ) r)))
    (hn : r-ρ < ‖z‖) : z ∈ interior (closure w.rail.support) := by
  let E := w.U ∪ w.V ∪ ball (0:ℂ) r
  have hs : E ⊆ w.rail.support ∪ closedBall 0 (r-ρ) := by
    rintro y (hy|hy)
    · exact Or.inl (Or.inl hy)
    by_cases he : y ∈ closedBall (0:ℂ) (r-ρ)
    · exact Or.inr he
    exact Or.inl (Or.inr ⟨hy,fun h => he h.1⟩)
  have hc := closure_mono hs
  rw [closure_union (s := w.rail.support),isClosed_closedBall.closure_eq] at hc
  have ho := isOpen_interior (s := closure E) |>.sdiff
    (isClosed_closedBall (x := (0:ℂ)) (ε := r-ρ))
  exact ho.subset_interior_iff.mpr (fun _ h => (hc (interior_subset h.1)).resolve_right h.2)
    ⟨hz,by rwa [mem_closedBall,dist_zero_right,not_le]⟩

private theorem axis_joint (hz : z ∈ interior (closure (w.U ∪ w.V ∪ ball (0:ℂ) r)))
    (hn : r-ρ < ‖z‖) (he : line r z = 0) : z ∈ w.rail.joint := by
  have hb : z ∈ support g r b (2*L) := Or.inr (by
    rw [mem_ball,dist_zero_right]
    exact w.axis_inside hz he)
  obtain ⟨j,hj,ht,_⟩ := w.base.strip_at hb hn
    (by rw [he,abs_zero]; exact (mul_pos two_pos w.base.radius).le)
  rw [w.joint_eq]
  exact pad_pair (at_axis (hj.trans he) ht)

private theorem strict_level (ha : 0 < a) (hρ : ρ ∈ levels a) (hσ : σ ∈ levels a)
    (hlt : ρ < σ) (hz : z ∈ closure (w.U ∪ w.V ∪ ball (0:ℂ) r))
    (hx : (s.part i).broad (lowCut ρ) (highCut a ρ) (orient i (line r z)))
    (hp : 0 < orient i (line r z)) :
    (s.part i).strict (lowCut σ) (highCut a σ)
      (orient i (line r (((r+ρ)/(r+σ)) • z))) := by
  have hr := w.base.reserve.pos
  have hq := ha.trans_le hσ.1
  let k := (r+ρ)/(r+σ)
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨div_pos (add_pos hr w.base.radius)
    (add_pos hr hq),(div_lt_one (add_pos hr hq)).mpr (add_lt_add_right hlt _)⟩
  have hm (h : orient i (line r z) < highCut a ρ) :
      orient i (line r (k • z)) = k*orient i (line r z) := by
    have he : |line r z| < 2*ρ := by
      rw [← abs_orient i,abs_of_pos hp]
      unfold highCut at h
      linarith only [h,hρ.1,ha]
    rw [line_exact hr hk (w.local_cross hz he)]
    cases i <;> simp [orient]
  have hu := across_high (r := r) (i := i) (z := z) hr ha hρ hσ hlt
  refine hx.strict ?_ ?_ hu
  · rcases lt_or_ge (orient i (line r z)) (highCut a ρ) with h|h
    · rw [hm h]
      exact mul_pos hk.1 hp
    exact lt_trans (by unfold highCut; linarith only [ha,hσ.2]) (hu h)
  intro h
  have he : orient i (line r z) < highCut a ρ := by
    unfold lowCut at h
    unfold highCut
    linarith only [h,hρ.2,ha]
  rw [hm he]
  exact (mul_le_mul_of_nonneg_left h hk.1.le).trans_lt (levels_order hr ha hρ hσ hlt).1

theorem grow (ha : 0 < a) (hρ : ρ ∈ levels a) (hσ : σ ∈ levels a) (hlt : ρ < σ)
    (H : w.rail.Bend (lowCut ρ) (highCut a ρ))
    (H' : W.rail.Bend (lowCut σ) (highCut a σ))
    (hd : ∀ z ∈ closure (w.U ∪ w.V ∪ ball (0:ℂ) r),
      ((r+ρ)/(r+σ)) • z ∈ interior (closure (W.U ∪ W.V ∪ ball (0:ℂ) r)))
    (hs : s.Fits) (hz : z ∈ closure (s.area (w.rail.flex H).gate.inner)) :
    ((r+ρ)/(r+σ)) • z ∈ interior (closure (s.area (W.rail.flex H').gate.inner)) := by
  have h₁ := w.base.radius
  have h₂ := W.base.radius
  have hr := w.base.reserve.pos
  let k := (r+ρ)/(r+σ)
  have hk : k ∈ Ioo (0:ℝ) 1 := ⟨div_pos (add_pos hr h₁) (add_pos hr h₂),
    (div_lt_one (add_pos hr h₂)).mpr (add_lt_add_right hlt _)⟩
  have hm : r-σ < k*(r-ρ) := by
    unfold k
    field_simp
    nlinarith only [hlt,h₁]
  have hj (hh : s.joint = true) (ht : k • z ∈ W.rail.joint) :
      k • z ∈ interior (closure (s.area (W.rail.flex H').gate.inner)) := by
    apply State.interior_central H' (W.flex_regions H') hh
    rw [W.joint_eq] at ht ⊢
    exact (isOpen_ball.union isOpen_ball).subset_interior_iff.mpr subset_closure ht
  rcases w.grow_source H hz with ⟨hh,hy⟩|⟨i,hy,hn,hx⟩
  · apply hj hh
    rw [W.joint_eq]
    rw [pair,closure_union] at hy
    have hlt' : ρ < r := by linarith only [w.base.span,h₁]
    exact hy.imp (station_inside h₁ hlt' hk hm) (station_inside h₁ hlt' hk hm)
  have hw : r-σ < ‖k • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk.1]
    exact hm.trans_le (mul_le_mul_of_nonneg_left hn hk.1.le)
  rcases hx.1.eq_or_lt with he|hp
  · have hu : line r z = 0 := by cases i <;> simpa [orient] using he.symm
    have hv : line r (k • z) = 0 := by
      rw [line_exact hr hk (w.local_cross hy (by rw [hu,abs_zero]; positivity)),hu,mul_zero]
    have hg : s.joint = true := by
      rcases hs with hh|hh
      · exact hh
      rcases hh i with hh|hh
      · rw [hh] at hx
        exact (show False from hx.2).elim
      rw [hh] at hx
      have ht : highCut a ρ ≤ orient i (line r z) := hx.2
      unfold highCut at ht
      linarith only [he,ht,ha,hρ.2]
    exact hj hg (W.axis_joint (hd _ hy) hw hv)
  exact State.interior_closure hs H' (W.flex_valid H') (W.flex_regions H')
    (W.support_inner (hd _ hy) hw) (w.strict_level ha hρ hσ hlt hy hx hp)

end UniqueCFT.Entropy.Sweep.Splice.Wall
end
