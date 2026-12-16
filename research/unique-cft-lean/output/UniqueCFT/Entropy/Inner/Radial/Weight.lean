module

public import UniqueCFT.Entropy.Inner.Polygon.Label
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inward normal speed along a rounding arc. The estimate for the
missing cosine term keeps the leading sine coefficient exact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set UniqueCFT.Geometry.Polygon

/-- Magnitude of the normal velocity at fixed inradius. -/
def radialWeight (n : ℕ) (θ : ℝ) := tan (turn n / 2) * sin θ - (1 - cos θ)

variable {n : ℕ} {θ : ℝ}

theorem sideFactor_ge_pi (hn : 2 ≤ n) : π ≤ sideFactor n := by
  unfold sideFactor
  linarith only [turn_mul (show 0 < n by omega),
    mul_le_mul_of_nonneg_left (tan_bounds hn).1 (Nat.cast_nonneg n)]

theorem radialWeight_cos (hn : 2 ≤ n) (θ : ℝ) :
    (radialWeight n θ + 1) * cos (turn n / 2) = cos (θ - turn n / 2) := by
  obtain ⟨hp,hu⟩ := turn_half hn
  have hc := cos_pos_of_mem_Ioo (x := turn n / 2)
    ⟨by linarith only [hp,pi_pos], by linarith only [hu,pi_pos]⟩
  rw [radialWeight, tan_eq_sin_div_cos, cos_sub]
  field_simp
  ring

theorem radialWeight_reflect (hn : 2 ≤ n) (θ : ℝ) :
    radialWeight n (turn n - θ) = radialWeight n θ := by
  obtain ⟨hp,hu⟩ := turn_half hn
  have hc := cos_pos_of_mem_Ioo (x := turn n / 2)
    ⟨by linarith only [hp,pi_pos], by linarith only [hu,pi_pos]⟩
  apply add_right_cancel (b := (1 : ℝ))
  apply mul_right_cancel₀ hc.ne'
  rw [radialWeight_cos hn, radialWeight_cos hn,
    show turn n - θ - turn n / 2 = -(θ - turn n / 2) by ring, cos_neg]

theorem radialWeight_error (hθ : θ ∈ Icc 0 (π/2)) :
    1 - cos θ ≤ θ * sin θ := by
  have hc := cos_nonneg_of_mem_Icc (x := θ)
    ⟨by linarith only [hθ.1,pi_pos],hθ.2⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self pi_pos.le))
  linarith only [sin_sq_add_cos_sq θ, mul_nonneg hc (sub_nonneg.mpr (cos_le_one θ)),
    mul_le_mul_of_nonneg_right (sin_le hθ.1) hs]

theorem radialWeight_nonneg_half (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n / 2)) :
    0 ≤ radialWeight n θ := by
  have hu := hθ.2.trans ((half_le_self (turn_half hn).1.le).trans (turn_half hn).2)
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hu.trans (half_le_self pi_pos.le))
  exact sub_nonneg.mpr ((radialWeight_error ⟨hθ.1,hu⟩).trans
    (mul_le_mul_of_nonneg_right (hθ.2.trans (tan_bounds hn).1) hs))

theorem radialWeight_nonneg (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n)) :
    0 ≤ radialWeight n θ := by
  rcases le_total θ (turn n / 2) with h | h
  · exact radialWeight_nonneg_half hn ⟨hθ.1,h⟩
  rw [← radialWeight_reflect hn θ]
  exact radialWeight_nonneg_half hn ⟨sub_nonneg.mpr hθ.2, by linarith only [h]⟩

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
