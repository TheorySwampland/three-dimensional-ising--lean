module

public import UniqueCFT.Observation.CellMixing

/-! Core cells and cosine observations. Truncation removes the test in an
inner box about the cell. A covariance estimate is used only when the
shell lies at least C localization radii away from the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Scale

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U F : Ω → ℝ} {G : ℝ → Ω → ℝ}
    {s : Scale} {B C A D P σ : ℝ} {z : Cell}

/-- Core estimate from separate second-moment bounds and the local
mixing inequality. The test G u agrees with the full observation outside
the box of radius u. -/
theorem controlled_core_of_covariance
    (hC : 1 ≤ C) (hβ : 0 ≤ s.β) (hA : 0 < A) (hP : 0 < P) (hD : 0 ≤ D)
    (hballBudget : A * P * (2 * C) ^ s.β ≤ B) (hshellBudget : D * A * P ≤ B)
    (hcount : layerCountFactor + 1 ≤ B)
    (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ (2 * s.h * (A * s.strength 1)) ^ 2)
    (hg : ∀ u : ℝ, s.TestRadius u → MemLp (G u) 2 μ)
    (hzero : ∃ a : ℝ, G 2 = fun _ => a)
    (hball : ∀ u : ℝ, s.TestRadius u →
      (∫ x, ((F - G u) x) ^ 2 ∂μ) ≤ (P * u ^ s.β) ^ 2)
    (hshell : ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
      (∫ x, ((G u - G (2 * u)) x) ^ 2 ∂μ) ≤ (P * u ^ s.β) ^ 2)
    (hmix : ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
      MixingBound μ U (G u - G (2 * u)) (D * (s.ratio / u) ^ (s.q + σ)))
    (he : z.corrected = covariance U F μ / (2 * s.h)) :
    s.ControlledCore B σ z := by
  have hρ := s.ratio_pos
  have hv := s.strength_pos zero_lt_one
  apply controlled_core_of_annuli hC hβ (mul_pos hA hP).le hballBudget hcount
    (fun u => covariance U (G u) μ / (2 * s.h))
  · obtain ⟨a, ha⟩ := hzero
    rw [ha, covariance_const_right, zero_div]
  · intro u htest
    have hu0 := htest.pos
    rw [he, ← sub_div, ← covariance_sub_right hU hF (hg u htest)]
    apply (normalized_covariance_of_sq s.hh (by positivity) (by positivity)
      hU (hF.sub (hg u htest)) hu (hball u htest)).trans_eq
    ring
  · intro u htest hcu hu1
    have hu0 := (mul_pos (zero_lt_one.trans_le hC) hρ).trans_le hcu
    have hg1 := hg u htest
    have hg2 := hg (2 * u) (htest.double hu1)
    rw [← sub_div, ← covariance_sub_right hU hg1 hg2]
    apply ((hmix u htest hcu hu1).normalized s.hh (by positivity) (by positivity) (by positivity)
      hU (hg1.sub hg2) hu (hshell u htest hcu hu1)).trans
    calc
      _ = D * A * P * s.strength 1 * ((s.ratio / u) ^ (s.q + σ) * u ^ s.β) := by ring
      _ ≤ _ := by gcongr

/-- For cosine observations it is enough to estimate the linear arguments
of the test and its truncations in second moment. -/
theorem controlled_core_of_cosine
    (hC : 1 ≤ C) (hβ : 0 ≤ s.β) (hA : 0 < A) (hP : 0 < P) (hD : 0 ≤ D)
    (hballBudget : A * P * (2 * C) ^ s.β ≤ B) (hshellBudget : D * A * P ≤ B)
    (hcount : layerCountFactor + 1 ≤ B)
    (hU : MemLp U 2 μ) (hF : MemLp F 2 μ)
    (hu : (∫ x, U x ^ 2 ∂μ) ≤ (2 * s.h * (A * s.strength 1)) ^ 2)
    (hg : ∀ u : ℝ, s.TestRadius u → MemLp (G u) 2 μ) (hzero : G 2 = 0)
    (hball : ∀ u : ℝ, s.TestRadius u →
      (∫ x, (F x - G u x) ^ 2 ∂μ) ≤ (P * u ^ s.β) ^ 2)
    (hshell : ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
      (∫ x, (G u x - G (2 * u) x) ^ 2 ∂μ) ≤ (P * u ^ s.β) ^ 2)
    (hmix : ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
      MixingBound μ U (fun x => Real.cos (G u x) - Real.cos (G (2 * u) x))
        (D * (s.ratio / u) ^ (s.q + σ)))
    (he : z.corrected = covariance U (fun x => Real.cos (F x)) μ / (2 * s.h)) :
    s.ControlledCore B σ z := by
  refine controlled_core_of_covariance (G := fun u x => Real.cos (G u x))
    hC hβ hA hP hD hballBudget hshellBudget hcount hU (memLp_cos hF) hu
    (fun u htest => memLp_cos (hg u htest)) ⟨1, by simp [hzero]⟩ ?_ ?_ hmix he
  · intro u htest
    exact (integral_sq_cos_sub_le hF (hg u htest)).trans (hball u htest)
  · intro u htest hcu hu1
    have hg1 := hg u htest
    have hg2 := hg (2 * u) (htest.double hu1)
    exact (integral_sq_cos_sub_le hg1 hg2).trans (hshell u htest hcu hu1)

end UniqueCFT.Observation.Scale
end
