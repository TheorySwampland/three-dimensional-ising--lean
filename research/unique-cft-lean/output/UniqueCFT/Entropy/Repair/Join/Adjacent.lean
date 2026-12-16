module

public import UniqueCFT.Entropy.Repair.Exit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The opposite rolling disk at the two endpoints of the repair.
At the exit the disk on the retained side may project into the
graph strip. Its vertical depth then exceeds the horizontal drift. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Geometry.FourArc Geometry.CapGraph Real Set Metric Sweep.Anchor

variable {G : CapGraph} {N R r a : ℝ}

theorem start_avoid (hp : Patch G (N*R) (N*r) a) (hn : 0 < N)
    (_hR : 0 < R) (_hr : 0 < r) (z : ℂ) (hx : 0 ≤ z.re)
    (hd : dist (-z) (pole (N*R)) < N*R) :
    z ∉ localSide G.body N (p₀ R r a) (angle (n₀ a)) r 1 := by
  intro hz
  have hv := (pole_below ((start_right hn hp hx).mp hz)).2.2
  have hw := (pole_below hd).2.2
  rw [Complex.neg_im] at hw
  exact hv.not_ge (neg_neg_iff_pos.mp hw).le

theorem exit_avoid (hp : Patch G (N*R) (N*r) a) (hn : 0 < N)
    (hR : 0 < R) (hr : 0 < r) (z : ℂ) (hx : 0 ≤ z.re)
    (hd : dist (-z) (pole (N*r)) < N*r) :
    z ∉ localSide G.body N (p₄ R r a) (angle (n₄ a)) (-R) (-1) := by
  let θ := angle (n₄ a)
  let f := frame N (p₄ R r a) θ (-R) (-1)
  let w := f z
  have hs := neg_lt_zero.mpr hR
  rw [localSide,mem_preimage,side,ite_eq_right hs.not_gt,mem_compl_iff,not_not]
  change w ∈ G.body
  have hm : N • p₄ R r a = G.T • normal θ := by
    unfold θ
    rw [hp.tiny.last.chart,hp.radius,← scale_p₄,FourArc.closure]
  have h₀ : f (-pole G.T) = 0 := by
    unfold f
    rw [frame,hm]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.neg_re,
      Complex.neg_im,turn_re,turn_im,face,pole,sign_of_neg hs,asComplex,normal,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,Complex.zero_re,Complex.zero_im] <;> ring
  have hw : ‖w‖ < G.T := by
    have he := frame_dist hs.ne (.inl (rfl : (-1:ℝ) = -1)) N θ (p₄ R r a) z (-pole G.T)
    change dist w (f (-pole G.T)) = _ at he
    rw [h₀,dist_zero_right,← dist_neg_neg z,neg_neg] at he
    rw [he]
    exact pole_mono (mul_pos hn hr) hd (by linarith only [hp.radius,hp.outer,hp.inner])
  by_cases hi : w ∈ G.strip
  · rcases le_or_gt G.b w.re with hh|hh
    · exact (G.outside (.inr hh)).mpr hw
    rw [G.on_strip hi]
    have hb : (N • p₄ R r a).1 = G.b := by rw [← scale_p₄,← hp.endx]
    have ht : G.height G.b = (N • p₄ R r a).2 := by
      rw [← hb,← scale_p₄]
      exact hp.trace _ (Or.inr hp.fourth.graph.finish)
    have hθ : |θ| ≤ 1/4 := hp.tiny.last.bound.trans hp.tiny.small
    have hsin : 0 < sin θ := by
      rw [hm,Prod.smul_fst,smul_eq_mul] at hb
      exact pos_of_mul_pos_right (hb.symm ▸ G.width : 0 < G.T * (normal θ).1) G.pos.le
    have hcos : sin θ < cos θ := by
      have h₂ := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
      linarith only [h₂,one_sub_sq_div_two_le_cos (x := θ),(le_abs_self (sin θ)).trans
        (abs_sin_le_abs.trans hθ)]
    have hy : 0 < z.im := neg_neg_iff_pos.mp (show -z.im < 0 from (pole_below hd).2.2)
    have he : w.re = G.b + cos θ*z.re - sin θ*z.im := by
      simp only [w,f,frame,Complex.add_re,turn_re,face,sign_of_neg hs,asComplex,hb]
      ring
    have hv : w.im = G.height G.b - sin θ*z.re - cos θ*z.im := by
      simp only [w,f,frame,Complex.add_im,turn_im,face,sign_of_neg hs,asComplex,ht]
      ring
    have hl := (abs_le.mp (G.change G.b w.re)).2
    rw [abs_of_pos (sub_pos.mpr hh)] at hl
    linarith only [he,hv,hl,mul_nonneg hsin.le hx,mul_nonneg (hsin.trans hcos).le hx,
      mul_lt_mul_of_pos_right hcos hy]
  exact (G.off_strip hi).mpr hw

end UniqueCFT.Entropy.Repair.Join
end
