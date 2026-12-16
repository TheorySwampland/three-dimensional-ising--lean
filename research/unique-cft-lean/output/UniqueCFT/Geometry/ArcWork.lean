module

public import UniqueCFT.Geometry.ArcTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-! Elementary comparison of the work and force of a two-wing contact.
The small-lattice estimate only uses an upper bound on the outer ray
and a single-site bound on the arc deficit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.ArcTail

open Real Set MeasureTheory

theorem tangent_identity {φ : ℝ} (hp : 0 < φ) (hq : φ < π) :
    tan (φ / 2) * sin φ = 1 - cos φ := by
  have hc := cos_pos_of_mem_Ioo
    (show φ / 2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩)
  have hs := sin_two_mul (φ / 2)
  have ht := cos_two_mul_eq_one_sub (φ / 2)
  rw [show 2 * (φ / 2) = φ by ring] at hs ht
  rw [tan_eq_sin_div_cos, hs, ht]
  field_simp
  ring

theorem tangent_le {φ : ℝ} (hp : 0 ≤ φ) (hq : φ ≤ π / 2) : tan (φ / 2) ≤ φ := by
  have ht : (1 : ℝ) / 2 ≤ cos (φ / 2) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith : 0 < cos (φ/2))]
  linarith only [sin_le (by linarith : 0 ≤ φ / 2), mul_le_mul_of_nonneg_left ht hp]

theorem force_nonneg (u : ArcTail) : 0 ≤ u.force := by
  have hs := sin_nonneg_of_nonneg_of_le_pi u.β_pos.le u.β_lt.le
  apply add_nonneg (mul_nonneg (mul_nonneg u.N_pos.le hs) u.ray_nonneg)
  apply mul_nonneg (mul_nonneg (sq_nonneg _) u.s_pos.le)
  apply intervalIntegral.integral_nonneg u.β_pos.le
  intro φ hφ
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans u.β_lt.le)) (u.nonneg φ hφ)

/-- A ray cost no larger than that of a sharp corner and a uniform
bound on the pressure differences suffice for this estimate. -/
theorem force_le (u : ArcTail) {τ b : ℝ} (hr : u.ray ≤ τ * tan (u.β / 2))
    (hg : ∀ φ ∈ Icc 0 u.β, u.gap φ ≤ 2 * b) :
    u.force ≤ u.N * (τ + 2 * u.N * u.s * b) * (1 - cos u.β) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi u.β_pos.le u.β_lt.le
  have ht := mul_le_mul_of_nonneg_left hr (mul_nonneg u.N_pos.le hs)
  have hi := intervalIntegral.integral_mono_on u.β_pos.le u.sine
    ((continuous_sin.intervalIntegrable _ _).mul_const (2 * b)) (fun φ hφ =>
      mul_le_mul_of_nonneg_left (hg φ hφ)
        (sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans u.β_lt.le)))
  rw [intervalIntegral.integral_mul_const, integral_sin, cos_zero] at hi
  apply (add_le_add ht (mul_le_mul_of_nonneg_left hi
    (mul_nonneg (sq_nonneg u.N) u.s_pos.le))).trans_eq
  linear_combination u.N * τ * tangent_identity u.β_pos u.β_lt

/-- The normalized work is dominated by the force times one physical
radius. The same estimate holds before sending the mesh to zero. -/
theorem work_le_force (u : ArcTail) (hp : u.β ≤ π / 2) :
    u.work / u.β ≤ u.s * u.force := by
  have hs := sin_nonneg_of_nonneg_of_le_pi u.β_pos.le u.β_lt.le
  have hi := intervalIntegral.integral_mono_on u.β_pos.le u.weight (u.sine.const_mul u.β) (by
    intro φ hφ
    rcases hφ.1.eq_or_lt with h | h
    · rw [← h, sin_zero, cos_zero]
      simp
    rw [← tangent_identity h (hφ.2.trans_lt u.β_lt), ← mul_assoc u.β]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((tangent_le h.le (hφ.2.trans hp)).trans hφ.2)
        (sin_nonneg_of_nonneg_of_le_pi h.le (hφ.2.trans u.β_lt.le))) (u.nonneg φ hφ))
  rw [intervalIntegral.integral_const_mul] at hi
  rw [div_le_iff₀ u.β_pos, work, force]
  have ht := mul_le_mul_of_nonneg_right (tangent_le u.β_pos.le hp)
    (mul_nonneg (mul_nonneg (mul_nonneg u.N_pos.le u.s_pos.le) hs) u.ray_nonneg)
  linarith only [ht, mul_le_mul_of_nonneg_left hi (sq_nonneg (u.N * u.s))]

end UniqueCFT.Geometry.ArcTail
end
