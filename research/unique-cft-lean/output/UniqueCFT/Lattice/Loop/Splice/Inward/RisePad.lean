module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the ordinary disk station the expansion moves the tangent
edge inward. The vertical gain dominates the horizontal drift of its
center, and also covers points whose signed coordinate changes sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor

variable (p : Track)

theorem origin_along : p.r+p.b*p.r/2 ≤ p.high (origin p.r p.b) ∧
    p.high (origin p.r p.b) ≤ p.r+2*(p.b*p.r) := by
  have hh : 1-p.c ≤ p.u^2 := by
    linarith only [p.unit,mul_nonneg p.c_pos.le (sub_nonneg.mpr p.c_le)]
  have hu := hh.trans (pow_le_pow_left₀ p.u_pos.le p.u_le 2)
  have hz := mul_le_mul_of_nonneg_right hu p.rad.le
  have he := mul_le_mul_of_nonneg_right p.small p.length.le
  rw [p.high_eq]
  simp only [origin]
  constructor
  · linarith only [hz,he,mul_le_mul_of_nonneg_right p.c_ge p.length.le,
      mul_pos p.u_pos p.length,p.length]
  linarith only [mul_le_mul_of_nonneg_right p.c_le p.rad.le,
    mul_le_mul_of_nonneg_right p.c_le p.length.le,mul_le_mul_of_nonneg_right p.u_le p.length.le,
    he,p.length]

theorem origin_lateral : |p.across (origin p.r p.b)| ≤ p.b*p.r/4 := by
  rw [p.across_eq]
  simp only [origin]
  have he : 2*p.b*(p.b*p.r+p.r)-2*p.b*p.r = 2*p.b*(p.b*p.r) := by ring
  rw [he,abs_of_pos (mul_pos p.c_pos (mul_pos (mul_pos two_pos p.pos) p.length))]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p.pos.le p.c_le)
    p.length.le,mul_le_mul_of_nonneg_right p.small p.length.le,p.length]

theorem along_lift (k : ℝ) (z : ℂ) :
    p.high (lift p.r p.b k z) = k*p.high z - (k-1)*p.high (origin p.r p.b) := by
  simp only [p.high_eq,lift_re,lift_im,origin]
  ring

theorem lateral_lift (k : ℝ) (z : ℂ) :
    p.across (lift p.r p.b k z) = k*p.across z - (k-1)*p.across (origin p.r p.b) := by
  simp only [p.across_eq,lift_re,lift_im,origin]
  ring

namespace Rise

variable {p : Track} {x y k : ℝ} {z : ℂ} (h : Rise p x y k)

include h

theorem deviation :
    |(k-1)*p.across (origin p.r p.b)| ≤ (k-1)*(p.b*p.r)/4 := by
  rw [abs_mul,abs_of_pos (sub_pos.mpr h.step)]
  linarith only [mul_le_mul_of_nonneg_left p.origin_lateral (sub_pos.mpr h.step).le]

theorem elevation : (k-1)*(p.b*p.r)/2 ≤ (k-1)*(p.high (origin p.r p.b)-p.r) ∧
    (k-1)*(p.high (origin p.r p.b)-p.r) ≤ 2*(k-1)*(p.b*p.r) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p.origin_along.1 (sub_pos.mpr h.step).le]
  linarith only [mul_le_mul_of_nonneg_left p.origin_along.2 (sub_pos.mpr h.step).le]

theorem pad_grow (hz : z ∈ closure h.start.pad) :
    lift p.r p.b k z ∈ h.finish.pad := by
  let w := lift p.r p.b k z
  have hh : ‖h.start.localFrame z‖ ≤ x := by
    have hc : Continuous h.start.localFrame := (Curve.frame_isometry _ _).continuous
    exact closure_minimal (s := h.start.pad) (fun _ h => (mem_ball_zero_iff.mp h).le)
      (isClosed_le hc.norm continuous_const) hz
  let u := h.finish.localFrame w - k • h.start.localFrame z
  have hu : |u.re| ≤ (k-1)*(p.b*p.r)/4 := by
    have he : u.re = (k-1)*p.across (origin p.r p.b) := by
      unfold u
      rw [Complex.sub_re,Complex.smul_re,smul_eq_mul,
        h.finish.frame_real,h.start.frame_real]
      change -p.across (lift p.r p.b k z) - k*(-p.across z) = _
      rw [p.lateral_lift]
      ring
    rw [he]
    exact h.deviation
  have hv : u.im = y-k*x-(k-1)*(p.high (origin p.r p.b)-p.r) := by
    unfold u
    rw [Complex.sub_im,Complex.smul_im,smul_eq_mul,h.finish.frame_imag,h.start.frame_imag]
    change (p.high (lift p.r p.b k z)-(p.r-y))-k*(p.high z-(p.r-x)) = _
    rw [p.along_lift]
    ring
  have hw : 0 ≤ u.im := by linarith only [hv,h.wide,h.elevation.2,h.margin]
  have hn := Complex.norm_le_abs_re_add_abs_im u
  rw [abs_of_nonneg hw] at hn
  have hl := norm_sub_norm_le (h.finish.localFrame w) (k • h.start.localFrame z)
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans h.step.le)] at hl
  change ‖h.finish.localFrame w‖ - k*‖h.start.localFrame z‖ ≤ ‖u‖ at hl
  apply mem_ball_zero_iff.mpr
  change ‖h.finish.localFrame w‖ < y
  linarith only [hh,hu,hv,hn,hl,h.margin,h.elevation.1,
    mul_le_mul_of_nonneg_left hh (zero_le_one.trans h.step.le)]

theorem pad_cross (ha : |p.across z| ≤ 2*(k-1)*(p.b*p.r))
    (hb : |p.high z-(p.r-x)| ≤ x) :
    lift p.r p.b k z ∈ h.finish.pad := by
  let w := lift p.r p.b k z
  let t := (k-1)*(p.b*p.r)
  have ht : 0 < t := h.margin
  have hy : 64*t < y := by
    have he : k*x + 64*t < y := by unfold t; linarith only [h.wide]
    linarith only [he,mul_pos (zero_lt_one.trans h.step) h.pos]
  have hx : |p.across w| ≤ 5*t := by
    rw [show p.across w = _ from p.lateral_lift k z]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul k,abs_of_pos (zero_lt_one.trans h.step)]
    unfold t
    linarith only [mul_le_mul_of_nonneg_left ha (zero_le_one.trans h.step.le),
      mul_le_mul_of_nonneg_right h.small.le h.margin.le,h.deviation,h.margin]
  have hh : |p.high w-(p.r-y)| ≤ y-t/2 := by
    rw [show p.high w = _ from p.along_lift k z,abs_le]
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (zero_le_one.trans h.step.le)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (zero_le_one.trans h.step.le)
    unfold t
    constructor <;> linarith only [h₁,h₂,h.wide,h.elevation.1,h.elevation.2,h.margin]
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hf := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he hf
  apply mem_ball_zero_iff.mpr
  rw [← sq_lt_sq₀ (norm_nonneg _) h.finish.size.le,h.finish.frame_sq]
  change p.across w ^ 2 + (p.high w - (p.r-y))^2 < y^2
  linarith only [he,hf,mul_lt_mul_of_pos_right hy ht,sq_nonneg t]

end Rise
end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
