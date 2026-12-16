module

public import UniqueCFT.Entropy.Repair.Join.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact moving branch and a small tangent disk on its other
side. The radius is independent of the offset along the arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Geometry.RepairField Set Real Metric Sweep.Anchor

variable {G : CapGraph} {N R r a x s θ δ β ρ : ℝ} {p : Plane} {j : Half} {z : ℂ}

theorem Track.locate (h : j.Track) (hp : Patch G (N*R) (N*r) a)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a) (hx : x ∈ Icc 0 (j.length a)) :
    |j.bearing a x| ≤ 1/4 ∧
      (N • j.center R r a x,normal (j.bearing a x)) ∈ contacts (N*R) (N*r) a := by
  rw [j.point hR hr,j.turn hR hr]
  exact h hp hn ho hx

theorem Track.branch (h : j.Track) (hp : Patch G (N*R) (N*r) a)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a)
    (hx : x ∈ Icc 0 (j.length a)) (hb : x+β ≤ j.length a) :
    Branch G N (j.center R r a x) (j.bearing a x) (j.signed R r) j.dir β := by
  have hs := (abs_pos.mp (j.positive hR hr).1)
  obtain ⟨ha,hc⟩ := h.locate hp hn hR hr ho hx
  have hw := hp.normals le_rfl hp.outer.le hp.inner.le
  obtain ⟨hl,hu⟩ := hp.contact (hw.split hc).1
  have hv := (abs_of_nonneg hl.1).trans_le (hl.2.trans G.short)
  refine ⟨hn,hs,j.direction,ha,hv,
    (G.height_range (hv.trans (by linarith only [G.pos]))).1.trans_eq hu,?_⟩
  intro φ hφ
  have hq := (h.locate hp hn hR hr ho
    (show x+φ ∈ Icc 0 (j.length a) from ⟨add_nonneg hx.1 hφ.1,
      (add_le_add_right hφ.2 x).trans hb⟩)).2
  have he := hp.trace _ (hw.split hq).1
  rw [j.point hR hr,j.translate hR hr] at he
  have hf := frame_tip hs j.direction N (j.center R r a x) (j.bearing a x) φ
  rw [circleArc,scale_end] at hf
  rw [hf]
  exact he

theorem Track.initial (h : j.Track) (hp : Patch G (N*R) (N*r) a)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a) :
    Branch G N (j.vertex R r a) (angle (j.start a)) (j.signed R r) j.dir (j.length a) := by
  have hx : (0 : ℝ) ∈ Icc 0 (j.length a) := ⟨le_rfl,abs_nonneg _⟩
  have he := h.branch hp hn hR hr ho hx (zero_add _).le
  have ht : j.center R r a 0 = j.vertex R r a := by
    rw [center,show j.bearing a 0 = angle (j.start a) by simp [bearing],circleArc_start]
  rwa [ht,show j.bearing a 0 = angle (j.start a) by simp [bearing]] at he

private theorem avoid_disk (hp : Patch G (N*R) (N*r) a)
    (hc : (N • p,normal θ) ∈ contacts (N*R) (N*r) a) (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1)
    (hρ : 0 < ρ) (h₁ : 2*ρ ≤ N*R) (h₂ : 2*ρ ≤ N*r) (h₃ : 2*ρ ≤ G.T/4)
    (hz : dist (-z) (pole ρ) < ρ) : z ∉ localSide G.body N p θ s δ := by
  have he : frame N p θ s δ (-pole ρ) = asComplex (N • p - (-(sign s)*ρ) • normal θ) := by
    apply Complex.ext <;> simp [frame,face,CapGraph.turn_re,CapGraph.turn_im,pole,asComplex,normal] <;>
      ring
  have hh : |-(sign s)*ρ| = ρ := by
    rcases hs.lt_or_gt with hs|hs <;> simp [sign_of_neg,sign_of_pos,hs,abs_of_pos hρ]
  have hn : -(sign s)*ρ ≠ 0 := abs_pos.mp (hρ.trans_eq hh.symm)
  have hv := hp.support_contact hc hn (by rw [hh]; exact h₁) (by rw [hh]; exact h₂)
    (by rw [hh]; exact h₃)
  have hm : frame N p θ s δ z ∈ ball (asComplex (N • p - (-(sign s)*ρ) • normal θ)) |-(sign s)*ρ| := by
    rw [← he,mem_ball,hh,frame_dist hs hd,← dist_neg_neg z,neg_neg]
    exact hz
  have ht := hv hm
  rw [localSide,mem_preimage,side]
  rcases hs.lt_or_gt with h|h
  · rw [ite_eq_right h.not_gt,mem_compl_iff,not_not]
    rw [ite_eq_left (show 0 < -(sign s)*ρ by rw [sign_of_neg h,neg_neg,one_mul]; exact hρ)] at ht
    exact ht
  rw [ite_eq_left h]
  rw [ite_eq_right (show ¬ 0 < -(sign s)*ρ by rw [sign_of_pos h,neg_one_mul]; exact (neg_lt_zero.mpr hρ).not_gt)] at ht
  exact ht

theorem Track.avoid (h : j.Track) (hp : Patch G (N*R) (N*r) a)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a)
    (hx : x ∈ Icc 0 (j.length a))
    (hρ : 0 < ρ) (h₁ : 2*ρ ≤ N*R) (h₂ : 2*ρ ≤ N*r) (h₃ : 2*ρ ≤ G.T/4)
    (hz : dist (-z) (pole ρ) < ρ) :
    z ∉ localSide G.body N (j.center R r a x) (j.bearing a x) (j.signed R r) j.dir :=
  avoid_disk hp (h.locate hp hn hR hr ho hx).2 (abs_pos.mp (j.positive hR hr).1)
    j.direction hρ h₁ h₂ h₃ hz

end UniqueCFT.Entropy.Repair.Join.Half
end
