module

public import StressTensor.Color.Cluster
import IsingI.Every

/-! Expanding the four signed tests leaves a strict positive limit
equal to one sixty-fourth of the negative fourth cumulant. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Cone UniqueCFT
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem expansion (hμ : IsSubsequentialScalingLimit ν p a μ) (f : Fin 4 → RealTest) (t : ℝ) :
    (∫ ω, word id (fun i => moved t (f i)) ω ∂μ.toMeasure) =
      ∑ c : Assignment, coeff c * mixedMoment μ (family c t f) := by
  have hw (ω : TemperedField) :
      word id (fun i => moved t (f i)) ω =
        ∑ c : Assignment, coeff c * ∏ i, ω (family c t f i) := by
    simp only [word, reading, id_eq, test, map_sum, map_smul, smul_eq_mul]
    rw [Fintype.prod_sum (κ := fun _ : Fin 4 => Fin 4)]
    simp only [Finset.prod_mul_distrib, coeff, family, copy]
  simp_rw [hw]
  rw [integral_finsetSum]
  · simp only [mixedMoment, integral_const_mul]
  · exact fun c _ => ((field_product_memLp hμ (family c t f)).integrable
      (by norm_num)).const_mul _

theorem word_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : Fin 4 → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    Tendsto (fun t : ℝ => ∫ ω, word id (fun i => moved t (f i)) ω ∂μ.toMeasure)
      atTop (𝓝 (fourthMomentDeficit μ f / 64)) := by
  simp_rw [expansion hμ f]
  rw [← fourth_sum μ f]
  exact tendsto_finsetSum _ fun c _ => (family_limit hμ c hf).const_mul (coeff c)

theorem word_eventually_pos (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : Fin 4 → RealTest} (hf : ∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x) :
    ∀ᶠ t : ℝ in atTop, 0 < ∫ ω, word id (fun i => moved t (f i)) ω ∂μ.toMeasure := by
  obtain ⟨_, _, _, hκ, _⟩ :=
    IsingI.every_subsequential_limit_is_non_gaussian_qft_normalized ν p a μ hμ
  have hd : 0 < fourthMomentDeficit μ f := by
    rw [fourthMomentDeficit_eq_neg_cumulant]
    exact neg_pos.mpr (hκ f hf)
  exact (word_limit hμ (fun i => (hf i).2)).eventually_const_lt (div_pos hd (by norm_num))

end StressTensor.Color
end
