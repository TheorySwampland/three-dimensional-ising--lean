module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition
import StressTensor.IsingIII.Covariance.Moment

/-! Absolute summability and a second-moment upper bound in the original
lattice normalization. Only the moving two-point clause of the supplied
realization is needed, so the conclusions hold for every given witness. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance

open QFTInfra.Foundation MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-- The two-stress scaling law implies a global bound in lattice units
and absolute summability even with a second-moment weight. -/
theorem summable_lattice_covariance (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (A D : Tensor) (hA : A.IsSymm) (htA : A.trace = 0)
    (hDsymm : D.IsSymm) (htD : D.trace = 0) :
    (∃ M : ℝ, 0 < M ∧ ∀ x : Site, |latticeCovariance ν ℓ A D x| ≤
      M / (1 + radius (latticePoint 1 x)) ^ 6) ∧
    Summable (fun x : Site => (1 + radius (latticePoint 1 x) ^ 2) *
      |latticeCovariance ν ℓ A D x|) := by
  have _ : IsMagneticCFTLimit ν z μ R Δ ∧ 0 < ℓ.1 ∧ 0 < ℓ.2 ∧ 0 < C := ⟨h, hD, hF, hC⟩
  have hd := StressTensor.IsingIII.Covariance.decay hT.stressTwoPoint hA htA hDsymm htD
  exact ⟨hd, StressTensor.IsingIII.Covariance.weighted_of_decay hd⟩

/-- The second moment grows at most as the number of lattice sites
meeting the fixed physical test region. -/
theorem stress_second_moment_upper (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (H : Point 2 → Tensor) (hH : IsTensorTest H) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ σ, (stressSum ℓ H a σ) ^ 2 ∂ν.val.toMeasure) ≤ M / a ^ 3 := by
  have _ : IsMagneticCFTLimit ν z μ R Δ ∧ 0 < ℓ.1 ∧ 0 < ℓ.2 ∧ 0 < C := ⟨h, hD, hF, hC⟩
  obtain ⟨M, hM, hm⟩ := StressTensor.IsingIII.Covariance.second_moment_bound hT.stressTwoPoint hH
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨M, hM, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one] with a ha ha'
  exact hm a ha ha'

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
