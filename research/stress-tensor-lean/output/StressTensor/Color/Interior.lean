module

public import StressTensor.Color.Main
public import StressTensor.Color.Dilation

/-! The positive vacuum word can be supported in any prescribed ball
centered at the intersection of the two mirrors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

theorem word_integral_dilate (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {n : ℕ} (c : Fin n → Fin 4) (f : Fin n → RealTest)
    (t : ℝ) :
    (∫ ω, word c (fun i => dilate Δ t (f i)) ω ∂μ.toMeasure) =
      ∫ ω, word c f ω ∂μ.toMeasure := by
  have hp := sample_preserving hs t
  have hm : AEStronglyMeasurable (word c f) (μ.toMeasure.map (sample Δ t)) := by
    rw [hp.map_eq]
    exact (word_memLp hμ c f).aestronglyMeasurable
  simp_rw [word_dilate]
  rw [← integral_map hp.aemeasurable hm, hp.map_eq]

theorem exists_positive_inside (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {r : ℝ} (hr : 0 < r) :
    ∃ f : Fin 4 → RealTest, (∀ i, Probe (f i)) ∧
      (∀ i, tsupport ⇑(f i) ⊆ inside r) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
      0 < ∫ ω, word id f ω ∂μ.toMeasure := by
  obtain ⟨f, hf, hd, hw⟩ := exists_positive hμ
  obtain ⟨t, ht⟩ := (eventually_all.mpr fun i => eventual_inside Δ (hf i) hr).exists
  refine ⟨fun i => dilate Δ t (f i), fun i => (hf i).dilate Δ t, ht,
    fun i j hij => dilate_disjoint Δ t (hf i) (hf j) (hd i j hij), ?_⟩
  rwa [word_integral_dilate hμ hs]

end StressTensor.Color
end
