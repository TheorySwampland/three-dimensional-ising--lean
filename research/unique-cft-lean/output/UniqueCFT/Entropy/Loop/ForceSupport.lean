module

public import UniqueCFT.Entropy.Loop.ForceRegion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rounded shoulder is the intersection of the strict supporting
half-planes of the initial circular arc. The tangent parameter covers
both rays and every interior support line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Real Set

variable {s y t u β θ : ℝ}

theorem reach_le_tangent (s : ℝ) (hy : 0 < y) (hu : u ∈ Ioc 0 t) :
    reach s t y ≤ tangent (2*s-y) u y := by
  unfold reach
  split
  next h =>
    exact circle_le_tangent (pos_of_mul_pos_left (hy.trans_le h) (sq_nonneg _)).le
      hu.1 hy.le
  next h => exact tangent_antitone hu.1 hu.2 hy.le (le_of_not_ge h)

theorem reach_attained (s : ℝ) (hy : 0 < y) (ht : 0 < t) :
    ∃ u ∈ Ioc 0 t, reach s t y = tangent (2*s-y) u y := by
  unfold reach
  split
  next h =>
    let k := 2*s-y
    have hk : 0 < k := pos_of_mul_pos_left (hy.trans_le h) (sq_nonneg _)
    let u := √(y/k)
    have hu : 0 < u := sqrt_pos.mpr (div_pos hy hk)
    have hs : u^2 = y/k := sq_sqrt (div_pos hy hk).le
    refine ⟨u,⟨hu,?_⟩,?_⟩
    · rw [←sq_le_sq₀ hu.le ht.le,hs,div_le_iff₀ hk,mul_comm]
      exact h
    · have he : √(y*k) * u = y := by
        rw [← sq_eq_sq₀ (by positivity) hy.le, mul_pow, hs, sq_sqrt (mul_pos hy hk).le]
        field_simp
      change √(y*k) = tangent k u y
      rw [tangent,hs,mul_div_cancel₀ _ hk.ne',eq_div_iff (by positivity : 2*u ≠ 0)]
      linarith only [he]
  exact ⟨t,⟨ht,le_rfl⟩,rfl⟩

def support (s θ : ℝ) (z : ℂ) := -sin θ * z.re + cos θ * (z.im + s)

private theorem support_test (s : ℝ) (z : ℂ) (hθ : θ ∈ Ioo 0 π) :
    support s θ z < s ↔ -z.re < tangent (2*s - -z.im) (tan (θ/2)) (-z.im) := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1)
    (by linarith only [hθ.2] : θ/2 < π/2)
  have hc : cos θ ≠ -1 := by
    rw [← cos_pi]
    exact (strictAntiOn_cos ⟨hθ.1.le,hθ.2.le⟩ ⟨pi_pos.le,le_rfl⟩ hθ.2).ne'
  rw [support, sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq θ hc,tangent]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem mem_left_iff_support (s : ℝ) (z : ℂ) (hb : β ∈ Ioo 0 π) :
    z ∈ left s β ↔ ∀ θ ∈ Icc 0 β, support s θ z < s := by
  have hu : β / 2 ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith only [hb.1,pi_pos],by linarith only [hb.2]⟩
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1) hu.2
  constructor
  · rintro ⟨hz,hx⟩ θ hθ
    rcases hθ.1.eq_or_lt with h | h
    · rw [← h,support,sin_zero,cos_zero]
      linarith only [hz]
    have he : θ / 2 ∈ Ioo (-(π/2)) (π/2) :=
      ⟨by linarith only [h,pi_pos],by linarith only [hθ.2,hb.2]⟩
    apply (support_test s z ⟨h,hθ.2.trans_lt hb.2⟩).mpr
    exact (neg_lt.mp hx).trans_le (reach_le_tangent s (neg_pos.mpr hz)
      ⟨tan_pos_of_pos_of_lt_pi_div_two (half_pos h) he.2,
        strictMonoOn_tan.monotoneOn he hu (by linarith only [hθ.2])⟩)
  intro h
  have hz : z.im < 0 := by
    have h₀ := h 0 ⟨le_rfl,hb.1.le⟩
    rw [support,sin_zero,cos_zero] at h₀
    linarith only [h₀]
  obtain ⟨v,hv,he⟩ := reach_attained s (neg_pos.mpr hz) ht
  have hl := arctan_le_arctan_iff.mpr hv.2
  rw [arctan_tan hu.1 hu.2] at hl
  have hv' : 2 * arctan v ∈ Ioc 0 β :=
    ⟨mul_pos two_pos (arctan_pos.mpr hv.1),by linarith only [hl]⟩
  have hh := (support_test s z ⟨hv'.1,hv'.2.trans_lt hb.2⟩).mp
    (h _ ⟨hv'.1.le,hv'.2⟩)
  rw [mul_div_cancel_left₀ _ two_ne_zero,tan_arctan,←he] at hh
  exact ⟨hz,neg_lt.mp hh⟩

end UniqueCFT.Entropy.Sweep.Shoulder
end
