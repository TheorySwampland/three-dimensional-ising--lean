module

public import UniqueCFT.Entropy.Repair.PairTrap
public import UniqueCFT.Geometry.ArcRegion
import Mathlib.Tactic.Linarith

/-! The four signed sections with their exact supports and both usable
endpoints in the original physical coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Real Set Metric Sweep.Anchor

structure SignedArc (G : CapGraph) (N : ℝ) (p u v : Plane) (s a : ℝ) : Prop where
  trace : ArcTrace G (N • p) u v (N*s)
  support : Supports G.body (N • p) u (N*s)
  start : (N • p).1 ∈ Icc 0 G.b
  finish : (N • arcEnd p u v s).1 ∈ Icc 0 G.b
  first : |angle u| ≤ 1/4
  last : |angle v| ≤ 1/4
  width : a ≤ |angle v-angle u|

variable {G : CapGraph} {g : Bend} {R r s N a β : ℝ} {p u v : Plane}

theorem SignedArc.head (h : SignedArc G N p u v s a) (hn : 0 < N) (hb : β ≤ a)
    (hi : N*|s| ∈ g.interval) : Ready g G N p (angle u) s 1 β :=
  (branch_head hn h.trace h.start h.first (hb.trans h.width)).ready h.trace.start h.support hi

theorem SignedArc.tail (h : SignedArc G N p u v s a) (hn : 0 < N) (hb : β ≤ a)
    (hi : N*|s| ∈ g.interval) : Ready g G N (arcEnd p u v s) (angle v) s (-1) β :=
  (branch_tail hn h.trace h.finish h.last (hb.trans h.width)).ready
    h.trace.finish (scaled_reanchor N h.support v) hi

theorem signed₀ (hp : Patch G (N*R) (N*r) a) (ho : Ordered a) :
    SignedArc G N (p₀ R r a) (n₀ a) (n₁ a) r a := by
  refine ⟨?_,?_,?_,?_,ho.zero.bound.trans ho.small,ho.first.bound.trans ho.small,?_⟩
  · rw [← scale_p₀]
    exact hp.first
  · rw [← scale_p₀]
    exact hp.support₀ ho
  · rw [← scale_p₀]
    exact (hp.contact (Or.inl (Or.inl (Or.inl hp.first.graph.start)))).1
  · change (N • p₁ R r a).1 ∈ _
    rw [← scale_p₁]
    exact (hp.contact (Or.inl (Or.inl (Or.inl hp.first.graph.finish)))).1
  linarith only [ho.one,ho.pos,le_abs_self (angle (n₁ a)-angle (n₀ a))]

theorem signed₁ (hp : Patch G (N*R) (N*r) a) (ho : Ordered a) :
    SignedArc G N (p₁ R r a) (n₁ a) (n₂ a) (-R) a := by
  refine ⟨?_,?_,?_,?_,ho.first.bound.trans ho.small,ho.second.bound.trans ho.small,?_⟩
  · rw [← scale_p₁,mul_neg]
    exact hp.second
  · rw [← scale_p₁,mul_neg]
    exact hp.support₁ ho
  · rw [← scale_p₁]
    exact (hp.contact (Or.inl (Or.inl (Or.inr hp.second.graph.start)))).1
  · change (N • p₂ R r a).1 ∈ _
    rw [← scale_p₂]
    exact (hp.contact (Or.inl (Or.inl (Or.inr hp.second.graph.finish)))).1
  linarith only [ho.two,ho.pos,neg_le_abs (angle (n₂ a)-angle (n₁ a))]

theorem signed₂ (hp : Patch G (N*R) (N*r) a) (ho : Ordered a) :
    SignedArc G N (p₂ R r a) (n₂ a) (n₃ a) r a := by
  refine ⟨?_,?_,?_,?_,ho.second.bound.trans ho.small,ho.third.bound.trans ho.small,?_⟩
  · rw [← scale_p₂]
    exact hp.third
  · rw [← scale_p₂]
    exact hp.support₂ ho
  · rw [← scale_p₂]
    exact (hp.contact (Or.inl (Or.inr hp.third.graph.start))).1
  · change (N • p₃ R r a).1 ∈ _
    rw [← scale_p₃]
    exact (hp.contact (Or.inl (Or.inr hp.third.graph.finish))).1
  linarith only [ho.three,ho.pos,le_abs_self (angle (n₃ a)-angle (n₂ a))]

theorem signed₃ (hp : Patch G (N*R) (N*r) a) (ho : Ordered a) :
    SignedArc G N (p₃ R r a) (n₃ a) (n₄ a) (-R) a := by
  refine ⟨?_,?_,?_,?_,ho.third.bound.trans ho.small,ho.last.bound.trans ho.small,?_⟩
  · rw [← scale_p₃,mul_neg]
    exact hp.fourth
  · rw [← scale_p₃,mul_neg]
    exact hp.support₃ ho
  · rw [← scale_p₃]
    exact (hp.contact (Or.inr hp.fourth.graph.start)).1
  · change (N • p₄ R r a).1 ∈ _
    rw [← scale_p₄]
    exact (hp.contact (Or.inr hp.fourth.graph.finish)).1
  linarith only [ho.four,ho.pos,neg_le_abs (angle (n₄ a)-angle (n₃ a))]

end UniqueCFT.Entropy.Repair
end
