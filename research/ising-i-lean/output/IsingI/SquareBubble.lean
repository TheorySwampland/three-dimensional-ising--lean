module

public import IsingI.BubbleDefinition
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.ContactKernel

/-!
# The square bubble at all positive radii

The lower bound follows from the cardinality of the cube. The upper bound
at radius one uses nonnegativity of the correlations. The axial version
uses the uniform comparison between the susceptibility and the axial value.
-/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A universal lower bound, independent of the bubble hypothesis. -/
theorem squareBubble_lower (ν : CriticalState) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 27 : ℝ) * boxSusceptibility ν n ^ 2 / (n : ℝ)^3 ≤
      ∑ x ∈ box n, spinCorrelation ν x ^ 2 := by
  have hcard : ((box n).card : ℝ) ≤ 27 * (n : ℝ)^3 := by
    simpa [show (2 + 1 : ℝ)^3 = 27 by norm_num] using card_box_mul_le 1 n hn
  have hcs : boxSusceptibility ν n ^ 2 ≤
      ((box n).card : ℝ) * ∑ x ∈ box n, spinCorrelation ν x ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [div_le_iff₀ (by positivity)]
  have hu := hcs.trans (mul_le_mul_of_nonneg_right hcard
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [hu]

variable {ν : CriticalState}

/-- Both constants hold on every positive integer radius, including one. -/
theorem UniformBubble.squareBubble (h : UniformBubble ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * boxSusceptibility ν n ^ 2 / (n : ℝ)^3 ≤ (∑ x ∈ box n, spinCorrelation ν x ^ 2) ∧
      (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤ C * boxSusceptibility ν n ^ 2 / (n : ℝ)^3 := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨1/27, max 1 C, by norm_num, by positivity, fun n hn => ⟨squareBubble_lower ν hn, ?_⟩⟩
  by_cases h₂ : 2 ≤ n
  · exact (h n h₂).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity))
  have h₁ : n = 1 := by omega
  subst n
  simp only [Nat.cast_one, one_pow, div_one]
  have hsq : (∑ x ∈ box 1, spinCorrelation ν x ^ 2) ≤ boxSusceptibility ν 1 ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun x _ => ν.spinCorrelation_nonneg x)
  exact hsq.trans (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))

/-- The equivalent two-sided estimate in terms of the axial two-point function. -/
theorem UniformBubble.squareBubble_axial (h : UniformBubble ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ)^3 * axialCorrelation ν n ^ 2 ≤ (∑ x ∈ box n, spinCorrelation ν x ^ 2) ∧
      (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤ C * (n : ℝ)^3 * axialCorrelation ν n ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := h.squareBubble
  obtain ⟨K, hK, hax⟩ := ν.hasEnergyBound.exists_susceptibility_le_axial ν.selectionMMS
  refine ⟨c / 27^2, C * K^2, by positivity, by positivity, fun n hn => ?_⟩
  have hq : 0 ≤ axialCorrelation ν n := ν.spinCorrelation_nonneg _
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hl, hu⟩ := h n hn
  constructor
  · calc
      _ = (c / 27^2) * ((n : ℝ)^3 * axialCorrelation ν n)^2 / (n : ℝ)^3 := by
        field_simp
      _ ≤ (c / 27^2) * (27 * boxSusceptibility ν n)^2 / (n : ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (ν.selectionMMS.axial_cube_le n hn) 2)
          (by positivity)) (by positivity)
      _ = c * boxSusceptibility ν n ^ 2 / (n : ℝ)^3 := by ring
      _ ≤ _ := hl
  · refine hu.trans ?_
    calc
      _ ≤ C * (K * (n : ℝ)^3 * axialCorrelation ν n)^2 / (n : ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (ν.boxSusceptibility_pos n).le (hax n hn) 2) hC.le) (by positivity)
      _ = _ := by field_simp

end IsingI
end
