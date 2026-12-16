module

public import UniqueCFT.Lattice.Loop.ContactSupport
public import UniqueCFT.Lattice.Loop.ContactPortionOpen
import Mathlib.Tactic.Linarith

/-!
Weak material on the separating line moves strictly inside a central
piece. Every other point enters the open side allowed by the new cut
levels. Thus a single variation buffers every quantum region used in
the first round, including states with no central disk.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve LineCut

variable {p q : Board} {z : ℂ} {a b c a' b' c' : ℝ} {s : State}

theorem axis_height (p : Board) (hx : side p.m z = 0) (hz : z ∈ closure p.sheet) :
    ‖z‖ ∈ Icc p.L p.D := by
  have he : p.sheet ⊆ {w | 2*p.ρ ≤ |side p.m w|} ∪ {w | ‖w‖ ∈ Icc p.L p.D} := by
    rintro w ((hw|hw)|hw)
    · exact Or.inl ((p.first w hw).1.trans (le_abs_self _))
    · left
      change 2*p.ρ ≤ |side p.m w|
      linarith only [neg_le_abs (side p.m w),(p.second w hw).1]
    exact Or.inr (Ioo_subset_Icc_self (p.track.band w hw))
  apply (closure_minimal he ((isClosed_le continuous_const (side_continuous p.m).abs).union
    (isClosed_Icc.preimage continuous_norm)) hz).resolve_left
  rw [mem_ofPred_eq,hx,abs_zero]
  exact (mul_pos two_pos p.pos).not_ge

namespace Growth
variable (g : Growth p q)
include g

theorem axis (hp : 0 < c) (hc : c < 2*p.ρ)
    (hx : side p.m z = 0) (hz : z ∈ closure (p.trimmed c).support) :
    z ∈ q.tightRail.gate.inner.joint := by
  have h₁ := p.axis_height hx (closure_mono (p.trim_sheet c) hz)
  have h₂ := closure_minimal (trim_upper hc) (p.outer_closed c) hz
  have he := h₂.resolve_left (by rw [mem_ofPred_eq,hx,abs_zero]; exact hp.not_ge)
  obtain ⟨o,ho,hw⟩ := mem_iUnion₂.mp he.2
  have hh : q.tightRail.joint ⊆ q.tightRail.gate.inner.joint := by
    intro w hw
    obtain ⟨k,hk,ht⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨k,hk,by rw [q.refined_base_eq]; exact ht⟩
  apply hh
  apply q.in_joint (g.active ho)
  rcases hw with hw|hw|hw
  · left
    apply (mem_outerBase q.pos).mpr
    rw [← g.angle,← g.outward,hx,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    have hy := (le_abs_self _).trans ((height_le_norm p.m o z).trans h₁.2)
    change p.D-3*p.ρ/2 ≤ height p.m o z at hw
    exact sq_lt_sq' (by linarith only [hw,p.pos,g.increasing])
      (by linarith only [hy,g.increasing])
  · exact Or.inl (g.outer hw)
  exact Or.inr (g.inner_base (by rw [hx,abs_zero]; exact (half_pos p.pos).le) hw h₁.1)

theorem state (hs : s.Fits)
    (hp : (p.trimmed c).Bend a b) (hq : (q.trimmed c').Bend a' b')
    (hbc : b < c) (hc : c < 2*p.ρ) (ha : a < a') (hb : b' < b) (hs' : c' < c)
    (hg : closure p.sheet ⊆ interior (closure q.sheet))
    (hv : ((q.trimmed c').flex hq).Valid) (hr : ((q.trimmed c').flex hq).gate.Regions) :
    closure (s.area ((p.trimmed c).flex hp).gate.inner) ⊆
      interior (closure (s.area ((q.trimmed c').flex hq).gate.inner)) := by
  intro z hz
  have hj (ht : s.joint = true) (hu : z ∈ q.tightRail.gate.inner.joint) :
      z ∈ interior (closure (s.area ((q.trimmed c').flex hq).gate.inner)) := by
    exact interior_maximal ((State.central _ ht).trans subset_closure)
      (collect_open fun _ _ => isOpen_interior) hu
  rcases State.closure_cases hp hz with ⟨ht,hu⟩|⟨i,hi,hx⟩
  · exact hj ht (g.joint hu)
  have he : 0 < b := by
    have hl : 5*p.ρ/4 ≤ a := hp.low
    have hg : a+p.ρ/4 ≤ b := hp.gap
    linarith only [hl,hg,p.pos]
  rcases hx.1.eq_or_lt with ht|ht
  · have hh : s.joint = true := by
      rcases hs with hs|hs
      · exact hs
      rcases hs i with hb|hb
      · rw [hb] at hx
        exact False.elim hx.2
      rw [hb] at hx
      exact (he.not_ge ((show b ≤ (p.trimmed c).coord i z from hx.2).trans_eq ht.symm)).elim
    have hx' : side p.m z = 0 := by
      apply abs_eq_zero.mp
      change |(p.trimmed c).x z| = 0
      rw [← abs_orient i]
      exact (congrArg abs ht.symm).trans abs_zero
    exact hj hh (g.axis (he.trans hbc) hc hx' hi)
  have hre : (q.trimmed c').coord i z = (p.trimmed c).coord i z := by
    change orient i (side q.m z) = orient i (side p.m z)
    rw [g.angle]
  apply State.interior_closure hs hq hv hr (g.support hs' hc hg hi) (i := i)
  rw [hre]
  exact hx.strict ht (fun hh => hh.trans_lt ha) (fun hh => hb.trans_le hh)

end Growth
end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
