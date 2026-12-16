module

public import UniqueCFT.Geometry.Repair.OuterChord
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Locate the image of the second point of tangency on the outer
circle. Its angle is measured from the pole used by the cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real Metric

variable {D R x t : ℝ} {c p q : ℂ}

theorem Relates.outer_angle (h : Relates D c p q)
    (hd : 1 ≤ D) (hc : ‖c‖ ≤ 1) (hc' : 0 ≤ c.re)
    (hp : ‖p‖ ≤ 1/8) (hp' : 0 ≤ p.re) (hz : edge (-R) p = 0)
    (hR : 0 < R) (hx : 1 ≤ x) (he : x*(2*R*c.im-D) = R) :
    ∃ θ ∈ Icc 0 (4*‖p‖), q = ray x θ := by
  have hx' := zero_lt_one.trans_le hx
  have hh := sq_pos_of_pos (norm_pos_iff.mpr (h.regular (zero_lt_one.trans_le hd)))
  have hq : edge x q = 0 := by
    have hu := h.signed he
    rw [hz,neg_zero,mul_zero] at hu
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hR.ne')).resolve_right hh.ne'
  have hn : 0 ≤ q.re := by
    apply nonneg_of_mul_nonneg_left _ hh
    rw [h.real]
    exact add_nonneg (mul_nonneg (zero_le_one.trans hd) hp') (mul_nonneg hc' (sq_nonneg _))
  have hl := h.size hd hc (by linarith only [hp])
  have hv : q.re ≤ 2*‖p‖ := (Complex.re_le_norm _).trans hl
  have hu := div_nonneg hn hx'.le
  have hw : q.re/x ≤ 2*‖p‖ := (div_le_self hn hx).trans hv
  let θ := arcsin (q.re/x)
  have hθ : 0 ≤ θ := arcsin_nonneg.mpr hu
  have hm : sin θ = q.re/x :=
    sin_arcsin (by linarith only [hu]) (by linarith only [hw,hp])
  have hk : θ ≤ 4*‖p‖ := by
    have hh' := mul_le_sin hθ (arcsin_mem_Icc _).2
    rw [hm] at hh'
    have hs : 1/2 ≤ (2:ℝ)/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
    linarith only [hh',hw,mul_le_mul_of_nonneg_right hs hθ]
  have hy : 0 < q.im+x := by
    linarith only [(abs_le.mp (Complex.abs_im_le_norm q)).1,hl,hp,hx]
  have he' : q.re = x*sin θ := by rw [hm,mul_div_cancel₀ _ hx'.ne']
  refine ⟨θ,⟨hθ,hk⟩,Complex.ext he' ?_⟩
  change q.im = x*(cos θ-1)
  have hb : q.im+x = x*cos θ := by
    rw [← sq_eq_sq₀ hy.le (mul_nonneg hx'.le (cos_nonneg_of_mem_Icc (arcsin_mem_Icc _)))]
    rw [edge,Complex.sq_norm,Complex.normSq_apply,he'] at hq
    linarith only [hq,congrArg (fun u => x^2*u) (sin_sq_add_cos_sq θ)]
  linarith only [hb]

theorem opposite_size (hR : R ∈ Icc (2:ℝ) 4) (ht : 0 ≤ t) :
    ‖ray R t‖ ≤ 4*t := by
  have hr : 0 < R := by linarith only [hR.1]
  have hh : ‖ray R t‖ ≤ R*t := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le ht),Complex.sq_norm,Complex.normSq_apply]
    simp only [ray]
    linarith only [congrArg (fun u => R^2*u) (sin_sq_add_cos_sq t),
      mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := t)) (sq_nonneg R)]
  exact hh.trans (mul_le_mul_of_nonneg_right hR.2 ht)

end UniqueCFT.Geometry.RepairArc
end
