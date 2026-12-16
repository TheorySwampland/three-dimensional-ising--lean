module

public import UniqueCFT.Entropy.Splice.Inward.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two additions meet only at the central tangency. A short
second ray lies between them. On both sides the vertical distance to
the tangent is a small fraction of the horizontal distance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Geometry.Collar.Chart

variable (p : Track) {z : ℂ}

def pocket := stream p.r p.b ∪ trail p.r p.b p.L

theorem length : 0 < p.b*p.r := mul_pos p.pos p.rad

theorem pocket_height (hz : z ∈ p.pocket) :
    0 < height p.r (z-pole p.r) ∧
    height p.r (z-pole p.r) < curvature * Geometry.Collar.Chart.gap p.r (z-pole p.r) := by
  rcases hz with hz|hz <;> exact ⟨hz.1,hz.2.1⟩

theorem pocket_slope (hz : z ∈ p.pocket) (hx : |z.re| ≤ 3*(p.b*p.r))
    (hy : |z.im| ≤ 2*(p.b*p.r)) : 64*|z.im| < |z.re| := by
  obtain ⟨h₀,h₁⟩ := p.pocket_height hz
  rw [shifted_height] at h₀
  rw [shifted_height,shifted_gap] at h₁
  have h₂ : 2*p.r*|z.im| < curvature*(z.re^2+z.im^2) := by
    rcases le_total 0 z.im with he|he
    · rw [abs_of_nonneg he]
      linarith only [h₁,sq_nonneg z.re,sq_nonneg z.im]
    rw [abs_of_nonpos he]
    have hk : 1 ≤ curvature := by unfold curvature; norm_num
    linarith only [h₀,mul_le_mul_of_nonneg_right hk
      (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))]
  have h₄ := mul_le_mul_of_nonneg_right hx (mul_nonneg curvature_pos.le (abs_nonneg z.re))
  have h₅ := mul_le_mul_of_nonneg_right hy (mul_nonneg curvature_pos.le (abs_nonneg z.im))
  have h₆ := mul_le_mul_of_nonneg_right p.narrow (mul_nonneg p.rad.le (abs_nonneg z.re))
  have h₇ := mul_le_mul_of_nonneg_right p.narrow (mul_nonneg p.rad.le (abs_nonneg z.im))
  rw [← sq_abs z.re,← sq_abs z.im] at h₂
  apply lt_of_mul_lt_mul_left _ p.rad.le
  linarith only [h₂,h₄,h₅,h₆,h₇,mul_nonneg p.rad.le (abs_nonneg z.re),
    mul_nonneg p.rad.le (abs_nonneg z.im)]

theorem front_size (hz : z ∈ stream p.r p.b) :
    0 < z.re ∧ z.re < p.b*p.r ∧ |z.im| < p.b*p.r/2 := by
  have hh : 2*Geometry.Collar.Chart.gap p.r (z-pole p.r) < p.b*(2*p.r*(z-pole p.r).re) := hz.2.2
  rw [shifted_gap,Complex.sub_re,show (pole p.r).re = 0 from rfl,sub_zero] at hh
  have hx : 0 < z.re := pos_of_mul_pos_right
    (show 0 < p.b*(2*p.r)*z.re by linarith only [hh,sq_nonneg z.re,sq_nonneg z.im])
    (mul_pos p.pos (mul_pos two_pos p.rad)).le
  refine ⟨hx,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [hh,sq_nonneg z.im]
  apply (sq_lt_sq₀ (abs_nonneg _) (half_pos p.length).le).mp
  rw [sq_abs]
  linarith only [hh,sq_nonneg (2*z.re-p.b*p.r)]

theorem inner_across (hx : z.re ≤ p.b*p.r) (hy : -2*(p.b*p.r) ≤ z.im) :
    p.b*p.r/2 < p.across z := by
  have h₁ : p.b*p.r*3/4 ≤ 2*p.b*(z.im+p.r)-z.re := by
    linarith only [hx,mul_le_mul_of_nonneg_left hy p.pos.le,
      mul_le_mul_of_nonneg_right p.small p.length.le,p.length]
  rw [p.across_eq]
  exact lt_of_lt_of_le (by linarith only [p.length] : p.b*p.r/2 < 99/100*(p.b*p.r*3/4))
    (mul_le_mul p.c_ge h₁ (by linarith only [p.length]) p.c_pos.le)

theorem inlet (hz : z ∈ right p.r p.b p.s p.d) : 0 < p.axisCut z := by
  obtain ⟨hx,hu,hy⟩ := p.front_size hz.1
  have ha := p.inner_across hu.le (by linarith only [(abs_lt.mp hy).1,p.length])
  exact lt_min (lt_min hx ((half_pos p.length).trans ha)) (by linarith only [hy,p.length])

theorem axis_box (hz : -2*p.ρ ≤ p.axisCut z) :
    -2*p.ρ ≤ z.re ∧ -2*p.ρ ≤ p.across z ∧ |z.im| ≤ 2*(p.b*p.r) ∧
      z.re ≤ 5*(p.b*p.r)/2 := by
  obtain ⟨hxy,ht⟩ := le_min_iff.mp hz
  obtain ⟨hx,hu⟩ := le_min_iff.mp hxy
  have hy : |z.im| ≤ 2*(p.b*p.r) := by linarith only [ht,p.inside,p.size]
  refine ⟨hx,hu,hy,?_⟩
  rw [p.across_eq] at hu
  by_contra! he
  have hh : 2*p.b*(z.im+p.r)-z.re < -(p.b*p.r/4) := by
    linarith only [he,mul_le_mul_of_nonneg_left (abs_le.mp hy).2 p.pos.le,
      mul_le_mul_of_nonneg_right p.small p.length.le,p.length]
  linarith only [hu,mul_lt_mul_of_pos_left hh p.c_pos,
    mul_le_mul_of_nonneg_right p.c_ge p.length.le,p.inside,p.size]

theorem trail_side (hz : z ∈ trail p.r p.b p.L) (ha : -2*p.ρ ≤ p.axisCut z) :
    z.re < 0 := by
  obtain ⟨hx,_,hy,hx'⟩ := p.axis_box ha
  have hs := p.pocket_slope (Or.inr hz) (abs_le.mpr
    ⟨by linarith only [hx,p.inside,p.size],by linarith only [hx',p.length]⟩) hy
  have he := (trail_wake hz).2.2
  rw [shifted_gap] at he
  by_contra! ht
  rw [abs_of_nonneg ht] at hs
  have hu : |z.im| ≤ z.re/2 := by linarith only [hs,abs_nonneg z.im]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  linarith only [hv,he,mul_le_mul_of_nonneg_right hx' ht,sq_nonneg z.re]

theorem outlet (hz : z ∈ left p.r p.b p.s p.d p.L) : p.axisCut z < 0 := by
  by_contra! he
  have hx := p.trail_side hz.1 (by linarith only [he,p.size])
  exact hx.not_ge (le_min_iff.mp (le_min_iff.mp he).1).1

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
