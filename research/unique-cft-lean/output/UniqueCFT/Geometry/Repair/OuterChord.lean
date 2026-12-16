module

public import UniqueCFT.Geometry.Repair.Local
public import UniqueCFT.Geometry.ArcChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Chord lengths and signed power of a point under the fractional
coordinate map. A disk on the opposite side becomes an exterior
tangent disk, with the contact point moved along the large circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real Metric

variable {D R x θ : ℝ} {c v w p q : ℂ}

theorem Relates.chord (h : Relates D c v w) (k : Relates D c p q)
    (hd : 1 ≤ D) (hc : ‖c‖ ≤ 1) (hp : ‖p‖ ≤ 1/2) :
    ‖w-q‖^2 * ‖(D:ℂ)+c*v‖^2 ≤ 4*‖v-p‖^2 := by
  let B := (D:ℂ) + c*v
  let E := (D:ℂ) + c*p
  have ht := zero_lt_one.trans_le hd
  have he : (w-q)*B*E = (D:ℂ)*(v-p) := by
    calc
      _ = w*B*E-q*E*B := by ring
      _ = _ := by rw [show w*B = v from h,show q*E = p from k]; unfold B E; ring
  have hk := congrArg (‖·‖) he
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le] at hk
  have hl : D ≤ 2*‖E‖ := by
    have h₁ := norm_sub_le_norm_add (D:ℂ) (c*p)
    rw [Complex.norm_real,Real.norm_of_nonneg ht.le,norm_mul] at h₁
    unfold E
    linarith only [hd,hp,h₁,mul_le_of_le_one_left (norm_nonneg p) hc]
  have hu : ‖w-q‖ * ‖B‖ ≤ 2 * ‖v-p‖ := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hk,mul_le_mul_of_nonneg_left hl
      (mul_nonneg (norm_nonneg (w-q)) (norm_nonneg B))]
  rw [← mul_pow,show 4*‖v-p‖^2 = (2*‖v-p‖)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) hu 2

theorem Relates.signed (h : Relates D c v w) (hx : x*(2*R*c.im-D) = R) :
    R * (edge x w * ‖(D:ℂ)+c*v‖^2) = x*D*(-edge (-R) v) := by
  rw [h.transform (show x*(D+2*(-R)*c.im) = -R by linarith only [hx])]
  linarith only [congrArg (fun a => a*edge (-R) v) hx]

theorem Relates.large (h : Relates D c v w) (k : Relates D c p q)
    (hd : 1 ≤ D) (hc : ‖c‖ ≤ 1) (hp : ‖p‖ ≤ 1/2)
    (hR : 0 < R) (hx : 1 ≤ x) (he : x*(2*R*c.im-D) = R)
    (hu : 100*R*‖v-p‖^2 < -edge (-R) v) :
    (1+10*x)*‖w-q‖^2 < edge x w := by
  have hx' := zero_lt_one.trans_le hx
  have ht := norm_pos_iff.mpr (h.regular (zero_lt_one.trans_le hd))
  have ha := h.chord k hd hc hp
  have hb := (mul_lt_mul_of_pos_left hu hx').trans_le
    (le_mul_of_one_le_left (mul_nonneg hx'.le
      ((show 0 ≤ 100*R*‖v-p‖^2 by positivity).trans hu.le)) hd)
  have hc' := mul_le_mul_of_nonneg_left (show 1+10*x ≤ 25*x by linarith only [hx])
    (mul_nonneg (sq_nonneg ‖w-q‖) (sq_nonneg ‖(D:ℂ)+c*v‖))
  apply lt_of_mul_lt_mul_left _ (mul_pos hR (sq_pos_of_pos ht)).le
  linarith only [h.signed he,hb,mul_le_mul_of_nonneg_left ha (mul_pos hR hx').le,
    mul_le_mul_of_nonneg_left hc' hR.le]

theorem outer_ball (hx : 0 < x) (hq : q = ray x θ)
    (he : (1+10*x)*‖w-q‖^2 < edge x w) :
    w ∈ ball ((⟨0,-x⟩:ℂ) + (x+1/10) • asComplex (normal θ)) (1/10) := by
  rw [mem_ball,← sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/10)]
  rw [hq,ray,edge,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im] at he
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im]
  simp only [asComplex,normal,smul_eq_mul] at he ⊢
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [he,congrArg (fun u => x*(1+10*x)*u) (sin_sq_add_cos_sq θ)]

end UniqueCFT.Geometry.RepairArc
end
