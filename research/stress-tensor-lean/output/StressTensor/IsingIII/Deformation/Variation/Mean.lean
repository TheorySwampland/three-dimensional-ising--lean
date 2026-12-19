module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
import StressTensor.IsingIII.Deformation.Variation.Linear
import StressTensor.IsingIII.Deformation.Variation.Expectation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A finite difference of cylinder expectations yields an actual
large Ward response at an interior time. The derivative is integrated
only after differentiability in magnetic mean square has been proved. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open Filter MeasureTheory
open QFTInfra.Foundation (Point)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ M t : ℝ} {v : Fin 3 → RealTest} {n : ℕ}

/-- Mean value theorem for a smooth path of compact tests transported
by the Ward operator. No bound on the number of coordinates is needed. -/
theorem mean_response (h : IsMagneticCFTLimit ν z μ R Δ)
    (u : ℝ → Fin n → RealTest) (G : (Fin n → ℝ) → ℝ)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (ht : 0 < t)
    (hs : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Point 2 => u z.1 i z.2))
    (hk : ∀ i, ∃ K : Set (Point 2), IsCompact K ∧ ∀ s, tsupport ⇑(u s i) ⊆ K)
    (hd : ∀ s ∈ Set.Icc 0 t, ∀ i x,
      HasDerivAt (fun b => u b i x) (wardTest Δ v (u s i) x) s)
    (hgap : M * t < |(∫ ψ : TemperedField, G (fun i => ψ (u t i)) ∂μ.toMeasure) -
      (∫ ψ : TemperedField, G (fun i => ψ (u 0 i)) ∂μ.toMeasure)|) :
    ∃ s ∈ Set.Ioo 0 t, IsCompactFamily (u s) ∧
      Integrable (fun ψ : TemperedField =>
        fderiv ℝ G (fun i => ψ (u s i)) (fun i => ψ (wardTest Δ v (u s i)))) μ.toMeasure ∧
      M < |∫ ψ : TemperedField,
        fderiv ℝ G (fun i => ψ (u s i)) (fun i => ψ (wardTest Δ v (u s i))) ∂μ.toMeasure| := by
  let A (s : ℝ) := ∫ ψ : TemperedField, G (fun i => ψ (u s i)) ∂μ.toMeasure
  let D (s : ℝ) (ψ : TemperedField) :=
    fderiv ℝ G (fun i => ψ (u s i)) (fun i => ψ (wardTest Δ v (u s i)))
  have he (s : ℝ) (hmem : s ∈ Set.Icc 0 t) :
      Integrable (D s) μ.toMeasure ∧ HasDerivAt A (∫ ψ, D s ψ ∂μ.toMeasure) s := by
    refine differentiable_expectation h u (fun i => wardTest Δ v (u s i)) s G hG hc ?_
    exact fun i => linearize h (fun b => u b i) _ s (hs i) (hk i) (hd s hmem i)
  obtain ⟨s,hst,hslope⟩ := exists_hasDerivAt_eq_slope A (fun b => ∫ ψ, D b ψ ∂μ.toMeasure)
    ht (fun b hb => (he b hb).2.continuousAt.continuousWithinAt)
    (fun b hb => (he b (Set.Ioo_subset_Icc_self hb)).2)
  refine ⟨s,hst,?_,(he s (Set.Ioo_subset_Icc_self hst)).1,?_⟩
  · intro i
    obtain ⟨K,hK,hsub⟩ := hk i
    exact hK.of_isClosed_subset (isClosed_tsupport _) (hsub s)
  change M < |∫ ψ, D s ψ ∂μ.toMeasure|
  rw [hslope, sub_zero, abs_div, abs_of_pos ht, lt_div_iff₀ ht]
  exact hgap

end StressTensor.IsingIII.Deformation.Variation
