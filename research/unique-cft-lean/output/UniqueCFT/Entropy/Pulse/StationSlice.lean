module

public import UniqueCFT.Entropy.Pulse.Variation.Station
public import UniqueCFT.Entropy.Pulse.Variation.Outside
public import UniqueCFT.Geometry.Pulse.Station.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two external disks and the attached arcs at both cuts are
preserved by an outward change of a straight word. This argument
also allows empty pieces on either side or in the marked interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Geometry.Pulse Geometry.Wedge Geometry.Pulse.Station PulseWord Set Variation

variable {R h τ k : ℝ} (s : Speed R h τ k) {w : Path}

include s in
theorem station_travel (hw : Path.Straight w) :
    Travel R (duration h w) |k| (pathBend h τ k w) (pathDrift h τ k w) where
  radius := s.radius
  speed := abs_nonneg _
  slow := (mul_comm _ _).trans_lt s.subluminal
  derivative := hasDerivAt_pathDrift _ _ _ _
  lip x y := pathBend_sub_le k w x y s.step s.shoulder s.short
  flat _ := s.ends hw

include s in
private theorem arc_mark (l r : Path) (side : Bool) (u : ℝ) :
    arc R (pathBend h τ k (l++r)) (pathDrift h τ k (l++r)) side (duration h l) u =
      transport h τ k l (rim R side u) := by
  rw [arc,bend_mark s,pathDrift_append,sub_self,
    (before k r s.step s.shoulder s.short (mul_pos s.shoulder s.step).le).2,add_zero,
    (trajectory_end k l s.step s.shoulder s.short).2]
  rfl

private theorem edge_top (w : Path) (a : ℝ) :
    edge R (pathBend h τ k w) (pathDrift h τ k w) R a =
      thread R (fun x => R - s.upperProfile w x) (s.top w a) := by
  rw [thread,s.upperProfile_top]
  simp only [top_apply,edge,arc,move,rim,orient_true,
    width_radius,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

private theorem edge_bottom (w : Path) (a : ℝ) :
    edge R (pathBend h τ k w) (pathDrift h τ k w) (-R) a =
      thread (-R) (fun x => R - s.lowerProfile w x) (s.bottom w a) := by
  rw [thread,s.lowerProfile_bottom]
  simp only [bottom_apply,edge,arc,move,rim,orient_true,
    width_neg,width_radius,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

theorem station_slice (l p r : Path) (hw : Path.Straight (l++p++r))
    (i : Rails (2*R) (duration h (l++p++r))) (hi : i.Guarded)
    {a : Shape} (ha : Placed s l p r a i) (hf : Outward s p a) :
    ∃ f : Slice, StationGraph s l p r i f := by
  let w := l++p++r
  let T := frame R (duration h w) (pathBend h τ k w) (pathDrift h τ k w)
    (duration h l) (duration h (l++p))
  have hxy : duration h l ≤ duration h (l++p) := by
    rw [duration_append]
    exact le_add_of_nonneg_right (duration_nonneg s.step.le p)
  have hy : duration h (l++p) ∈ Icc 0 (duration h w) := by
    refine ⟨duration_nonneg s.step.le _,?_⟩
    rw [show w = l++p++r from rfl,duration_append h (l++p) r]
    exact le_add_of_nonneg_right (duration_nonneg s.step.le r)
  have hx : duration h l ∈ Icc 0 (duration h w) :=
    ⟨duration_nonneg s.step.le _,hxy.trans hy.2⟩
  have t := s.station_travel hw
  have hu : Slice.Bound T (range (Station.upper i)) := by
    obtain ⟨ε,he,hε⟩ := ha.near_upper hf
    apply t.adjusted hx hy (Or.inl rfl) (s.top w)
      (fun z => R - s.upperProfile w z) (fun z => R - i.g z) (s.edge_top w)
      (continuous_const.sub i.g_cont) ⟨ε,he,fun z hz => congrArg (R - ·) (hε z hz)⟩
    intro z v hv
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
      (sub_le_sub_left ((ha.le hf).1 z) R)) (sub_nonpos.mpr hv.2)
  have hd : Slice.Bound T (range (Station.lower i)) := by
    obtain ⟨ε,he,hε⟩ := ha.near_lower hf
    apply t.adjusted hx hy (Or.inr rfl) (s.bottom w)
      (fun z => R - s.lowerProfile w z) (fun z => R - i.k z) (s.edge_bottom w)
      (continuous_const.sub i.k_cont) ⟨ε,he,fun z hz => congrArg (R - ·) (hε z hz)⟩
    intro z v hv
    exact mul_nonneg (sub_nonneg.mpr (sub_le_sub_left ((ha.le hf).2 z) R))
      (sub_nonneg.mpr hv.1)
  obtain ⟨f,hu',hd',ht⟩ := t.section hx hy hxy hi hu hd
  refine ⟨f,fun x => hu' (mem_range_self x),fun x => hd' (mem_range_self x),?_,?_,?_,?_⟩
  · intro u hmem
    apply ht
    obtain ⟨hb,hc⟩ := t.flat 0 (fun h => lt_irrefl _ h.1)
    exact .inl (.inl ⟨u,hmem,by rw [arc,hb,hc,move_zero]⟩)
  · intro u hmem
    apply ht
    obtain ⟨hb,hc⟩ := t.flat (duration h w) (fun h => lt_irrefl _ h.2)
    exact .inr (.inr ⟨u,hmem,by rw [arc,hb,hc,cap_eq_move]; rfl⟩)
  · intro u hmem
    apply ht
    exact .inl (.inr ⟨u,hmem,by rw [List.append_assoc]; exact s.arc_mark l (p++r) false u⟩)
  intro u hmem
  exact ht (.inr (.inl ⟨u,hmem,s.arc_mark (l++p) r true u⟩))

end UniqueCFT.Entropy.Pulse.Speed
end
