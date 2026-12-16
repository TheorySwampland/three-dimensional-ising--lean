module

public import UniqueCFT.Entropy.Repair.Trace
public import UniqueCFT.Entropy.Repair.CapComparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same-sign start consists of two exact circular sides throughout
the first local window. The retained side is exact on its entire half
plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Real Set Metric Sweep.Anchor

variable {G : CapGraph} {N R r a : ℝ} {z : ℂ}

theorem scale_p₀ (N R r a : ℝ) : p₀ (N*R) (N*r) a = N • p₀ R r a := by
  rw [p₀,p₀,smul_smul,mul_add,mul_left_comm N 2]

theorem scale_p₁ (N R r a : ℝ) : p₁ (N*R) (N*r) a = N • p₁ R r a := by
  rw [p₁,p₁,scale_p₀,scale_end]

theorem scale_p₂ (N R r a : ℝ) : p₂ (N*R) (N*r) a = N • p₂ R r a := by
  rw [p₂,p₂,scale_p₁,← mul_neg,scale_end]

theorem scale_p₃ (N R r a : ℝ) : p₃ (N*R) (N*r) a = N • p₃ R r a := by
  rw [p₃,p₃,scale_p₂,scale_end]

theorem scale_p₄ (N R r a : ℝ) : p₄ (N*R) (N*r) a = N • p₄ R r a := by
  rw [p₄,p₄,scale_p₃,← mul_neg,scale_end]

theorem start_frame (hr : 0 < r) (N R a : ℝ) (z : ℂ) :
    frame N (p₀ R r a) (angle (n₀ a)) r 1 z =
      Complex.mk (-z.re) (z.im + N*(R+2*r)) := by
  apply Complex.ext <;> simp [frame,p₀,n₀,angle,CapGraph.turn_zero,
    asComplex,face,sign_of_pos hr]

theorem start_left (hn : 0 < N) (hp : Patch G (N*R) (N*r) a)
    (hz : ‖z‖ ≤ N*r*a/2) (hx : z.re < 0) :
    z ∈ startSide G.body N R r a ↔ z ∈ ball (pole (N*r)) (N*r) := by
  have hr := (mul_pos_iff_of_pos_left hn).mp hp.inner
  have ht := hp.first
  rw [scale_p₀] at ht
  have hs := branch_head (β := a) hn ht
    (by simp only [p₀,n₀,normal_zero,Prod.smul_fst,smul_eq_mul,mul_zero]
        exact ⟨le_rfl,G.width.le⟩) (hp.tiny.zero.bound.trans hp.tiny.small)
    (by linarith only [hp.tiny.one,hp.tiny.pos,le_abs_self (angle (n₁ a)-angle (n₀ a))])
  have ha : a ∈ Ioc 0 (1/2:ℝ) := ⟨hp.tiny.pos,by linarith only [hp.tiny.small]⟩
  have hl : a/2 ≤ sin a := by
    have hv : 1/2 ≤ (2:ℝ)/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
    linarith only [mul_le_mul_of_nonneg_right hv ha.1.le,
      mul_le_sin ha.1.le (by linarith only [ha.2,two_le_pi] : a ≤ π/2)]
  have hm := mul_le_mul_of_nonneg_left hp.tiny.small hp.inner.le
  have hu : -z.re ≤ N*|r| * sin a := by
    rw [abs_of_pos hr]
    linarith only [hz,(neg_le_abs _).trans (Complex.abs_re_le_norm z),
      mul_le_mul_of_nonneg_left hl hp.inner.le]
  have hy : -(N*|r|) < z.im := by
    rw [abs_of_pos hr]
    linarith only [hm,hp.inner,hz,(abs_le.mp (Complex.abs_im_le_norm z)).1]
  have he := hs.mem ha hx.le hu hy
    (by linarith only [hp.radius,hp.outer,hp.inner,hm,hz]) (.inl hr)
  rw [abs_of_pos hr] at he
  exact he

theorem start_right (hn : 0 < N) (hp : Patch G (N*R) (N*r) a)
    (hx : 0 ≤ z.re) :
    z ∈ startSide G.body N R r a ↔ z ∈ ball (pole (N*(R+2*r))) (N*(R+2*r)) := by
  have hr := (mul_pos_iff_of_pos_left hn).mp hp.inner
  rw [startSide,localSide,mem_preimage,side,ite_eq_left hr,start_frame hr,
    G.outside (.inl (neg_nonpos.mpr hx)),hp.radius,mem_ball,dist_eq_norm,
    show N*R + 2*(N*r) = N*(R+2*r) by ring]
  have he : ‖Complex.mk (-z.re) (z.im+N*(R+2*r))‖ = ‖z-pole (N*(R+2*r))‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
      Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    simp [pole]
  rw [he]

end UniqueCFT.Entropy.Repair
end
