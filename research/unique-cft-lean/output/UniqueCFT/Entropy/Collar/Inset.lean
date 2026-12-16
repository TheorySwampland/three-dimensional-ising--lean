module

public import UniqueCFT.Geometry.Roll.ExteriorRear
public import UniqueCFT.Entropy.Collar.Wing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The old circular sweep, in either orientation, stays behind the
moved contact of the straight sweep. Both separation estimates hold
uniformly in the turning angle and in the time of the short sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Chart

open Set Real Metric
open scoped ComplexConjugate

structure Inset (R b β : ℝ) (z : ℂ) : Prop where
  parabola : height R z ≤ 34*gap R z
  side : 4*(b*(2*R*z.re)) ≤ gap R z
  lower : R^2*β^2 ≤ 256*gap R z

variable {R b β K r s d θ : ℝ} {z u v p : ℂ}

theorem Inset.mem (h : Inset R b β z) (hK : 34 ≤ K) (hz : 0 < height R z) :
    z ∈ rear R b K := by
  refine ⟨hz,h.parabola.trans (mul_le_mul_of_nonneg_right hK (gap_nonneg _ _)),?_⟩
  linarith only [h.side,gap_nonneg R z]

private theorem far (hR : 0 < R) (hb : b ∈ Icc 0 (1/128)) (hc : β ∈ Icc 0 1)
    (hg : R^2 ≤ 256*gap R z) : Inset R b β z := by
  have hh : height R z = gap R z + 2*R*(z.im-R) := by
    rw [height,gap,Complex.normSq_apply]
    ring
  have hy : (z.im-R)^2 ≤ gap R z := le_add_of_nonneg_left (sq_nonneg _)
  have hx : z.re^2 ≤ gap R z := le_add_of_nonneg_right (sq_nonneg _)
  constructor
  · linarith only [hg,hh,hy,sq_nonneg (R - 16*(z.im-R)),gap_nonneg R z]
  · rcases le_total z.re 0 with he|he
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos hb.1
          (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hR).le he))).trans (gap_nonneg _ _)
    linarith only [hg,hx,sq_nonneg (R - 16*z.re),
      mul_le_mul_of_nonneg_right hb.2 (mul_nonneg hR.le he)]
  · have hh' : β^2 ≤ 1 := by simpa using pow_le_pow_left₀ hc.1 hc.2 2
    exact (mul_le_of_le_one_right (sq_nonneg R) hh').trans hg

private theorem rear_direction (hr : 0 < r) (hd : 3*r/2 ≤ d)
    (hp : ‖p‖ ≤ 5*d/6) (hx : r ≤ ‖p‖) (hθ : θ ∈ Icc 0 π)
    (hz : dist p (Roll.center d θ) < r) :
    p.re < 0 ∧ ‖p‖^2 - r^2 ≤ 6*p.re^2 := by
  have hh := (sq_lt_sq₀ dist_nonneg hr.le).mpr hz
  rw [Roll.dist_center_sq] at hh
  have hd' : 0 < d := by linarith only [hr,hd]
  have hy := (Complex.im_le_norm p).trans hp
  have hc := sub_nonneg.mpr (cos_le_one θ)
  constructor
  · by_contra! ha
    have hu := mul_nonneg ha (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    have hv := mul_nonneg (show 0 ≤ d-p.im by linarith only [hy,hd']) hc
    linarith only [hh,(sq_le_sq₀ hr.le (norm_nonneg _)).mpr hx,
      mul_nonneg hd'.le (add_nonneg hu hv)]
  have hv := mul_nonneg (show 0 ≤ 5*d-6*p.im by linarith only [hy]) (mul_nonneg hd'.le hc)
  linarith only [hh,hv,sq_nonneg (6*p.re+d*sin θ),sq_nonneg (d*(1-cos θ)),
    congrArg (fun y => d^2*y) (sin_sq_add_cos_sq θ)]

private theorem near_size (hR : 0 < R) (hg : 256*gap R z < R^2) :
    15*R/16 ≤ z.im ∧ ‖z‖ ≤ 17*R/16 := by
  have hy : (z.im-R)^2 ≤ gap R z := le_add_of_nonneg_left (sq_nonneg _)
  have ht : |z.im-R| ≤ R/16 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [hy,hg]
  refine ⟨by linarith only [(abs_le.mp ht).1],?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Complex.sq_norm,Complex.normSq_apply]
  unfold gap at hg
  linarith only [hg,mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hR.le]

private theorem tilt_side (hu : ‖u‖ = 1) (ha : 0 ≤ u.re) (hc : 0 < u.im)
    (hR : 0 < R) (hs : s ≤ R*u.im/64) (hi : 15*R/16 ≤ z.im)
    (hv : v.re < 0) (hz : dist z (u*v) ≤ s) :
    z.re ≤ v.re ∧ z.re ≤ -(R*u.im/2) := by
  have hh := Complex.re_le_norm (conj u * (z-u*v))
  rw [norm_mul,Complex.norm_conj,hu,one_mul,← dist_eq_norm] at hh
  have he : u.re^2+u.im^2 = 1 := by
    have he' : ‖u‖^2 = 1 := by rw [hu,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply] at he'
    linarith only [he']
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im] at hh
  have hl : u.re*z.re ≤ v.re - R*u.im/2 := by
    linarith only [hh,congrArg (fun y => y*v.re) he,hz,hs,
      mul_le_mul_of_nonneg_left hi hc.le,mul_pos hR hc]
  have hn : z.re ≤ 0 := by
    by_contra! hp
    linarith only [mul_nonneg ha hp.le,hl,hv,mul_pos hR hc]
  have hx := mul_le_mul_of_nonpos_right ((Complex.re_le_norm u).trans_eq hu) hn
  constructor <;> linarith only [hx,hl,hv,mul_pos hR hc]

theorem inset (hR : 0 < R) (hb : b ∈ Icc 0 (1/128))
    (hu : ‖u‖ = 1) (ha : 0 ≤ u.re) (hc : 0 < u.im)
    (hs : s ≤ R*u.im^2/64) (hr : R-s ≤ r) (hr' : r ≤ R) (hd : 3*r/2 ≤ d)
    (hx : r ≤ ‖v‖)
    (hv : ∃ p : ℂ, p.re = v.re ∧ ‖p‖ = ‖v‖ ∧ ∃ θ ∈ Icc 0 π, dist p (Roll.center d θ) < r)
    (hz : dist z (u*v) ≤ s) : Inset R b u.im z := by
  have hi := (Complex.im_le_norm u).trans_eq hu
  rcases le_or_gt (R^2) (256*gap R z) with hg|hg
  · exact far hR hb ⟨hc.le,hi⟩ hg
  have hs₁ : s ≤ R*u.im/64 := hs.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hc.le hi) hR.le)
    (by norm_num))
  have hs₂ := hs₁.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hR.le hi)
    (by norm_num))
  obtain ⟨hy,hz'⟩ := near_size hR hg
  have h₀ : 0 ≤ s := dist_nonneg.trans hz
  have hh : |‖z‖ - ‖u*v‖| ≤ s := (abs_norm_sub_norm_le z (u*v)).trans (by rwa [← dist_eq_norm])
  rw [norm_mul,hu,one_mul] at hh
  have hr₀ : 0 < r := by linarith only [hR,hs₂,hr]
  obtain ⟨p,hp,hn,θ,hθ,ht⟩ := hv
  have hq : ‖p‖ ≤ 5*d/6 := by
    linarith only [hn,hz',(abs_le.mp hh).1,hs₂,hR,hr,hd]
  have hv' := rear_direction hr₀ hd hq (hn.symm ▸ hx) hθ ht
  rw [hp,hn] at hv'
  obtain ⟨hl,hm⟩ := tilt_side hu ha hc hR hs₁ hy hv'.1 hz
  have hg' : z.re^2 ≤ gap R z := le_add_of_nonneg_right (sq_nonneg _)
  have hn' := hl.trans hv'.1.le
  have h₁ : v.re^2 ≤ z.re^2 := by
    simpa only [neg_sq] using (sq_le_sq₀ (neg_nonneg.mpr hv'.1.le)
      (neg_nonneg.mpr hn')).mpr (neg_le_neg hl)
  have h₂ : (R*u.im/2)^2 ≤ z.re^2 := by
    rw [← neg_sq z.re]
    exact (sq_le_sq₀ (by positivity) (neg_nonneg.mpr hn')).mpr (by linarith only [hm])
  constructor
  · have he := mul_le_mul_of_nonneg_right (abs_le.mp hh).2
      (add_nonneg (norm_nonneg z) (norm_nonneg v))
    have hf : ‖z‖ + ‖v‖ ≤ 4*R := by linarith only [hz',(abs_le.mp hh).1,hR,hs₂]
    rw [height,Complex.normSq_eq_norm_sq]
    linarith only [he,mul_le_mul_of_nonneg_left hf h₀,(sq_le_sq₀ hr₀.le hR.le).mpr hr',
      hv'.2,h₁,h₂,hg',mul_le_mul_of_nonneg_left hs hR.le,sq_nonneg z.re]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos hb.1
        (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hR).le hn'))).trans (gap_nonneg _ _)
  linarith only [h₂,hg',sq_nonneg z.re]

end UniqueCFT.Geometry.Collar.Chart
end
