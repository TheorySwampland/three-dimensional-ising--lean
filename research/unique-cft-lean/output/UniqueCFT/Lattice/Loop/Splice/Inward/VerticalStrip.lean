module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalRoom
import Mathlib.Tactic.Linarith

/-! Inside the central strip every retained point has a positive
normal depth. The curvature bound controls the square of its
transverse distance, including on the active wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve

variable {p : Track} {B U V : Set ℂ} (h : Vertical p B U V) {q : ℝ} {z : ℂ}

theorem close_side (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (hz : z ∈ (h.line q hq).support) (hn : z ∉ (h.line q hq).joint)
    (hx : |z.re| ≤ 2*q) :
    ∃ j, 0 < rise p j z ∧ rise p j z < q ∧
      z.re^2 + rise p j z^2 ≤ 2*p.s*rise p j z := by
  rw [h.joint_eq hq] at hn
  have hc := (h.support_room hq hl hs hz).resolve_right hn
  have hm : p.ρ/4+q/2+64*|z.re| ≤ p.ρ/2+q := by linarith only [hs,hx,hq]
  have hi := hc.2
  rw [max_eq_left hm] at hi
  obtain ⟨hy,ht⟩ := abs_lt.mp hi
  have hr : |z.re| ≤ p.ρ/4 := by linarith only [hx,hs,p.size]
  have hu (j : Bool) : rise p j z < q := by
    cases j
    · exact (by linarith only [ht] : z.im < q)
    exact (by linarith only [hy] : -p.ρ-z.im < q)
  rcases hz with ha|hb
  · have he := (h.activity z ha hr).1
    have hnz : z.re ≠ 0 := ha.elim (fun hz => (h.inlet z hz).ne') (fun hz => (h.outlet z hz).ne)
    refine ⟨false,?_,hu false,he⟩
    have hp : 0 < 2*p.s*z.im := (add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero hnz) (sq_nonneg z.im)).trans_le he
    exact pos_of_mul_pos_right hp (mul_nonneg (by norm_num) (p.rad.trans_le p.upper).le)
  have hh : ∃ j, dist z (focus p j) < radius p j := by
    by_contra! hn'
    apply hb.1
    exact (h.locality z hr).mpr ⟨abs_le.mpr (by constructor <;>
      linarith only [hy,ht,hs,p.size]),hn' false,hn' true⟩
  obtain ⟨j,hj⟩ := hh
  have he := (sq_lt_sq₀ dist_nonneg (radius_pos p j).le).mpr hj
  rw [← sub_neg,focus_sq] at he
  have hi : 0 < 2*radius p j*rise p j z := by
    linarith only [he,sq_nonneg z.re,sq_nonneg (rise p j z)]
  have hv := pos_of_mul_pos_right hi (mul_nonneg (by norm_num) (radius_pos p j).le)
  exact ⟨j,hv,hu j,by linarith only [he,mul_le_mul_of_nonneg_right (radius_upper p j) hv.le]⟩

theorem on_axis (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (hz : z ∈ (h.line q hq).B \ (h.line q hq).hole) (hx : (h.line q hq).x z = 0) :
    z ∈ (h.line q hq).joint ∪ (h.line q hq).seam := by
  apply Or.inl
  by_contra hn
  change z.re = 0 at hx
  obtain ⟨j,hv,hu,_⟩ := h.close_side hq hl hs (Or.inr hz) hn
    (by rw [hx,abs_zero]; linarith only [hq])
  have hp : z ∈ pad p q j := by
    rw [← go_disk,mem_preimage,mem_ball,dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [go_re,hx,neg_zero,abs_zero,zero_add,go_im,abs_lt]
    constructor <;> linarith only [hv,hu,hq]
  rw [h.joint_eq hq] at hn
  apply hn
  cases j
  · exact Or.inl hp
  exact Or.inr hp

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
