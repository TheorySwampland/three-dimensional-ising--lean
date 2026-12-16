module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Cost of discarding the outer ray and the far half of a two-arc
reference contact in the sine-weighted integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Set Real MeasureTheory

/-- The ratio of the two angular weights is tan(φ/2). -/
theorem tail_weight {β φ : ℝ} (hβ : 0 < β) (hπ : β < π) (h : φ ∈ Icc (β / 2) β) :
    β * sin φ ≤ 4 * (1 - cos φ) := by
  have hp : 0 < φ / 2 := by linarith [h.1]
  have hq : φ / 2 < π / 2 := by linarith [h.2]
  have hc := cos_pos_of_mem_Ioo ⟨by linarith, hq⟩
  have he : tan (φ / 2) * sin φ = 1 - cos φ := by
    have hs := sin_two_mul (φ / 2)
    have ht := cos_two_mul_eq_one_sub (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at hs ht
    rw [tan_eq_sin_div_cos, hs, ht]
    field_simp
    ring
  rw [← he, ← mul_assoc]
  have hs := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ φ) (h.2.trans hπ.le)
  exact mul_le_mul_of_nonneg_right (by linarith [h.1, le_tan hp.le hq]) hs

/-- A comparison between the isolated rounded wedge and the two-wing
reference, before truncating its force integral. N is the factor taking
the physical radius s to lattice units. -/
structure ArcTail where
  N : ℝ
  s : ℝ
  β : ℝ
  ray : ℝ
  gap : ℝ → ℝ
  N_pos : 0 < N
  s_pos : 0 < s
  β_pos : 0 < β
  β_lt : β < π
  ray_nonneg : 0 ≤ ray
  nonneg : ∀ φ ∈ Icc 0 β, 0 ≤ gap φ
  sine : IntervalIntegrable (fun φ => sin φ * gap φ) volume 0 β
  weight : IntervalIntegrable (fun φ => (1 - cos φ) * gap φ) volume 0 β

namespace ArcTail

/-- Full force I measured on this side, in physical units. -/
def force (u : ArcTail) : ℝ :=
  u.N * sin u.β * u.ray + u.N ^ 2 * u.s * ∫ φ in (0 : ℝ)..u.β, sin φ * u.gap φ

/-- Part of the force retained in a half-angle contact measurement. -/
def near (u : ArcTail) : ℝ :=
  u.N ^ 2 * u.s * ∫ φ in (0 : ℝ)..(u.β / 2), sin φ * u.gap φ

/-- The nonnegative work W on the same wing. -/
def work (u : ArcTail) : ℝ :=
  u.N * u.s * tan (u.β / 2) * sin u.β * u.ray +
    (u.N * u.s) ^ 2 * ∫ φ in (0 : ℝ)..u.β, (1 - cos φ) * u.gap φ

theorem left {β : ℝ} {f : ℝ → ℝ} (h : 0 ≤ β) (hf : IntervalIntegrable f volume 0 β) :
    IntervalIntegrable f volume 0 (β / 2) := by
  apply hf.mono_set
  rw [uIcc_of_le (div_nonneg h (by norm_num : (0:ℝ) ≤ 2)), uIcc_of_le h]
  exact Icc_subset_Icc le_rfl (half_le_self h)

theorem right {β : ℝ} {f : ℝ → ℝ} (h : 0 ≤ β) (hf : IntervalIntegrable f volume 0 β) :
    IntervalIntegrable f volume (β / 2) β := by
  apply hf.mono_set
  rw [uIcc_of_le (half_le_self h), uIcc_of_le h]
  exact Icc_subset_Icc (div_nonneg h (by norm_num : (0:ℝ) ≤ 2)) le_rfl

theorem far_bound (u : ArcTail) :
    u.β * (∫ φ in (u.β / 2)..u.β, sin φ * u.gap φ) ≤
      4 * ∫ φ in (0 : ℝ)..u.β, (1 - cos φ) * u.gap φ := by
  have hp := u.β_pos.le
  have h := intervalIntegral.integral_mono_on (half_le_self hp)
    ((right hp u.sine).const_mul u.β) ((right hp u.weight).const_mul 4) (by
      intro φ hφ
      have hg := u.nonneg φ ⟨(div_nonneg hp (by norm_num : (0:ℝ) ≤ 2)).trans hφ.1, hφ.2⟩
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tail_weight u.β_pos u.β_lt hφ) hg)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hn := intervalIntegral.integral_nonneg (μ := volume) (f := fun φ => (1 - cos φ) * u.gap φ)
    (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2)) (fun φ hφ => mul_nonneg (sub_nonneg.mpr (cos_le_one φ))
      (u.nonneg φ ⟨hφ.1, hφ.2.trans (half_le_self hp)⟩))
  rw [← intervalIntegral.integral_add_adjacent_intervals (left hp u.weight) (right hp u.weight)]
  linarith only [h, hn]

/-- Uniform truncation estimate. No comparison of the sizes of N and β
is required, and no separate bound on the full force enters. -/
theorem truncation (u : ArcTail) :
    u.s * u.β * |u.force - u.near| ≤ 4 * u.work := by
  have hp := u.β_pos.le
  have hs := sin_nonneg_of_nonneg_of_le_pi hp u.β_lt.le
  have hr := mul_nonneg (mul_nonneg (mul_nonneg u.N_pos.le u.s_pos.le) hs) u.ray_nonneg
  have hc : u.β ≤ 4 * tan (u.β / 2) := by
    linarith [le_tan (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2)) (by linarith [u.β_lt] : u.β / 2 < π / 2)]
  have hn := intervalIntegral.integral_nonneg (μ := volume) (f := fun φ => sin φ * u.gap φ)
    (half_le_self hp) (fun φ hφ => by
      have hh := (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2)).trans hφ.1
      exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hh (hφ.2.trans u.β_lt.le))
        (u.nonneg φ ⟨hh, hφ.2⟩))
  have he : u.force - u.near =
      u.N * sin u.β * u.ray + u.N ^ 2 * u.s * ∫ φ in (u.β / 2)..u.β, sin φ * u.gap φ := by
    rw [force, near, ← intervalIntegral.integral_add_adjacent_intervals
      (left hp u.sine) (right hp u.sine)]
    ring
  rw [he, abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg u.N_pos.le hs) u.ray_nonneg)
    (mul_nonneg (mul_nonneg (sq_nonneg _) u.s_pos.le) hn)), work]
  linarith only [mul_le_mul_of_nonneg_right hc hr,
    mul_le_mul_of_nonneg_left u.far_bound (sq_nonneg (u.N * u.s))]

end ArcTail
end UniqueCFT.Geometry
end
