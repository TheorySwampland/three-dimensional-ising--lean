module

public import UniqueCFT.Lattice.Signed.Pattern
public import UniqueCFT.Lattice.Mixing.GermMoment
import Mathlib.Tactic.Ring

/-! The ordinary relative mixing estimate, tested on one cylinder,
bounds the centered finite-record predictor pointwise. Neither support
size nor a lower bound on the probability of the cylinder is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A W : Finset Site} {F : SpinConfiguration → ℝ}

theorem spinCov_pattern_right (hf : SpinLocal A F) (w : Pattern W) :
    spinCov ν F (patternInd w) =
      (recordMean ν.val A W F w - ∫ σ, F σ ∂ν.val.toMeasure) *
        ν.val.toMeasure.real (cylinder w) := by
  have he : (fun σ => recordPrediction ν.val A W F σ * patternInd w σ) =
      fun σ => recordMean ν.val A W F w * patternInd w σ := by
    funext σ
    by_cases h : σ ∈ cylinder w
    · rw [recordPrediction, show readPattern W σ = w from h]
    · simp [patternInd, h]
  rw [spinCov, ← recordPrediction_pair ν.val hf (patternInd_local w), he,
    integral_const_mul, patternInd_mean, sub_mul]

theorem spinCov_pattern_left (hf : SpinLocal A F) (w : Pattern W) :
    spinCov ν (patternInd w) F =
      (recordMean ν.val A W F w - ∫ σ, F σ ∂ν.val.toMeasure) *
        ν.val.toMeasure.real (cylinder w) := by
  rw [← spinCov_pattern_right ν hf w, spinCov, spinCov,
    mul_comm (∫ σ, patternInd w σ ∂ν.val.toMeasure)]
  simp only [mul_comm (patternInd w _)]

theorem exists_prediction_centered :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ A B : Finset Site, (∀ x ∈ A, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ B, R ≤ latticeRadius (x - o)) →
      (∀ F : SpinConfiguration → ℝ, SpinLocal A F → ∀ σ,
        |recordPrediction ν.val A B F σ - ∫ τ, F τ ∂ν.val.toMeasure| ≤
        C * Real.sqrt (density ν R / density ν r) * (∫ τ, |F τ| ∂ν.val.toMeasure)) ∧
      (∀ H : SpinConfiguration → ℝ, SpinLocal B H → ∀ σ,
        |recordPrediction ν.val B A H σ - ∫ τ, H τ ∂ν.val.toMeasure| ≤
        C * Real.sqrt (density ν R / density ν r) * (∫ τ, |H τ| ∂ν.val.toMeasure)) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_unrestricted_exterior ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro o r R hr hR A B hA hB
  have hs (F H : SpinConfiguration → ℝ) (hf : SpinLocal A F) (hh : SpinLocal B H) :
      |spinCov ν F H| ≤ C * Real.sqrt (density ν R / density ν r) *
        (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) := by
    have hu := h o r R hr hR A B hA hB F H hf hh 0 (Or.inl rfl)
    rw [spin_mixing_iff ν hf hh, Real.rpow_zero, mul_one] at hu
    exact hu
  constructor
  · intro F hf σ
    let w := readPattern B σ
    have he := hs F _ hf (patternInd_local w)
    rw [spinCov_pattern_right ν hf, patternInd_abs, abs_mul,
      abs_of_pos (Report.pattern_positive ν w)] at he
    exact le_of_mul_le_mul_right he (Report.pattern_positive ν w)
  · intro H hh σ
    let w := readPattern A σ
    have he := hs _ H (patternInd_local w) hh
    rw [spinCov_pattern_left ν hh, patternInd_abs, abs_mul,
      abs_of_pos (Report.pattern_positive ν w), mul_right_comm _ (ν.val.toMeasure.real (cylinder w))
        (∫ σ, |H σ| ∂ν.val.toMeasure)] at he
    exact le_of_mul_le_mul_right he (Report.pattern_positive ν w)

end UniqueCFT.Mixing
end
