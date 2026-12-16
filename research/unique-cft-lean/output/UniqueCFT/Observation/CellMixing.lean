module

public import UniqueCFT.Observation.CellAnnulus
public import UniqueCFT.Observation.CellCovariance

/-! From local moment estimates and spatial mixing to the per-cell
covariance bounds. The nonscreened inner ball uses Cauchy–Schwarz.
All other test increments are estimated on separated supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U F : Ω → ℝ} {A P D h : ℝ}

/-- Cauchy–Schwarz at the scale of a symmetric difference quotient. -/
theorem normalized_covariance_of_sq (hh : 0 < h) (hA : 0 < A) (hP : 0 < P)
    (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ (2 * h * A) ^ 2)
    (hf : (∫ x, F x ^ 2 ∂μ) ≤ P ^ 2) :
    |covariance U F μ / (2 * h)| ≤ A * P := by
  have hp : 0 < 2 * h := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (abs_covariance_le_of_sq hU hF (mul_pos hp hA) hP hu hf).trans_eq (by ring)

/-- A spatial mixing bound controls covariance after exactly the same
normalization, now with a geometric factor D. -/
theorem MixingBound.normalized (mix : MixingBound μ U F D)
    (hh : 0 < h) (hD : 0 ≤ D) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ (2 * h * A) ^ 2)
    (hf : (∫ x, F x ^ 2 ∂μ) ≤ P ^ 2) :
    |covariance U F μ / (2 * h)| ≤ D * A * P := by
  have hp : 0 < 2 * h := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (mix.of_sq hD hU hF (mul_nonneg hp.le hA) hP hu hf).trans_eq (by ring)

/-- If the second variable is uniformly bounded, the first absolute
moment of that variable is bounded without a second-moment estimate. -/
theorem MixingBound.normalized_bounded (mix : MixingBound μ U F D)
    (hh : 0 < h) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ (2 * h * A) ^ 2)
    (hf : ∀ᵐ x ∂μ, |F x| ≤ 1) :
    |covariance U F μ / (2 * h)| ≤ D * A := by
  have hp : 0 < 2 * h := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply mix.trans
  have h1 := integral_abs_le_of_sq hU (mul_nonneg hp.le hA) hu
  calc
    _ ≤ D * (2 * h * A) * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_left h1 hD) (integral_abs_le_one hF hf)
      (integral_nonneg fun _ => abs_nonneg _) (by positivity)
    _ = _ := by ring

namespace Scale

variable {s : Scale} {B C σ d : ℝ} {z : Cell}

/-- The local bound for a cell of width d/N before division by h. -/
theorem strength_scale (s : Scale) {d : ℝ} (hd : 0 < d) :
    s.h * s.strength d = s.M ^ 5 * (d / s.N * s.h) ^ (1 - s.δ) := by
  rw [strength, Real.mul_rpow (div_nonneg hd.le s.N_pos.le) s.hh.le,
    sub_eq_add_neg, Real.rpow_add s.hh, Real.rpow_one]
  ring

/-- The outer two-box estimate uses the unmodified test function. -/
theorem controlled_outer_of_covariance (hd : 1 ≤ d) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hbudget : D * A ≤ B)
    (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ (2 * s.h * (A * s.strength d)) ^ 2)
    (hf : ∀ᵐ x ∂μ, |F x| ≤ 1)
    (mix : MixingBound μ U F (D * s.ratio ^ (s.q + σ) * d ^ (-s.q)))
    (he : z.corrected = covariance U F μ / (2 * s.h)) :
    s.ControlledOuter B σ d z := by
  have hd0 := zero_lt_one.trans_le hd
  have hr := s.ratio_pos
  have hv := s.strength_pos hd0
  unfold ControlledOuter
  rw [he]
  apply (mix.normalized_bounded s.hh (by positivity) (by positivity) hU hF hu hf).trans
  calc
    _ = D * A * s.strength d * s.ratio ^ (s.q + σ) * d ^ (-s.q) := by ring
    _ ≤ _ := by gcongr

/-- The initial exterior strip uses the same mixing estimate, at distance L. -/
theorem boundary_of_covariance (hA : 0 ≤ A) (hD : 0 ≤ D) (hbudget : D * A ≤ B)
    (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ (2 * A * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) ^ 2)
    (hf : ∀ᵐ x ∂μ, |F x| ≤ 1) (mix : MixingBound μ U F (D * s.L ^ (-s.q))) :
    |covariance U F μ / (2 * s.h)| ≤ B * s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) := by
  have hl := s.L_pos
  have hh := s.hh
  have hn := s.N_pos
  rw [show 2 * A * s.N ^ 4 * s.L * s.h ^ (1 - s.δ) =
      2 * s.h * (A * s.N ^ 4 * s.L * s.h ^ (-s.δ)) from by
    rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_one]
    ring] at hu
  apply (mix.normalized_bounded hh (by positivity) (by positivity) hU hF hu hf).trans
  calc
    _ = D * A * s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hl, Real.rpow_one]
      ring
    _ ≤ _ := by gcongr

end Scale
end UniqueCFT.Observation
end
