module

public import IsingI.Every
public import IsingI.StatisticalMechanics
public import IsingI.Auxiliary
public import IsingI.Variance

/-! Declarations with the names and types in the variance-normalized
comparator. The general positive deterministic multipliers are treated in
IsingI.Existence, IsingI.Universal, IsingI.NonGaussian and IsingI.Every. -/

@[expose] public section

namespace QFTModel.Ising3D.QuantumFieldTheory

open QFTInfra.WightmanAxiom (WightmanFamily)

theorem exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ), IsVanishingMesh a ∧
      ∀ p : NormalizationTest, ∃ (μ : FieldLaw) (R : WightmanFamily 2),
        IsQFTLimit ν p a μ R := by
  obtain ⟨ν, a, z, μ, R, h⟩ := IsingI.exists_nonzero_qft_limit
  refine ⟨ν, a, h.mesh, fun p => ?_⟩
  obtain ⟨u, T, _, hT, _⟩ := h.variance_units p
  exact ⟨μ.map (fun ω => u • ω), T, hT⟩

theorem every_subsequential_limit_is_qft (ν : CriticalState) (p : NormalizationTest)
    (a : ℕ → ℝ) (μ : FieldLaw) (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ R : WightmanFamily 2, IsQFTLimit ν p a μ R := by
  obtain ⟨hn, z, hw⟩ := IsingI.variance_as_weak_limit (ν := ν) h
  obtain ⟨R, hR⟩ := IsingI.every_subsequential_limit_is_qft ν a z μ h.1 hw hn
  exact ⟨R, IsingI.variance_qft h hR.reconstruction⟩

theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ), IsVanishingMesh a ∧
      ∀ p : NormalizationTest, ∃ (μ : FieldLaw) (R : WightmanFamily 2),
        IsNonGaussianQFTLimit ν p a μ R := by
  obtain ⟨ν, a, z, μ, R, h⟩ := IsingI.exists_non_gaussian_qft_limit
  refine ⟨ν, a, h.mesh, fun p => ?_⟩
  obtain ⟨u, T, _, hT, _⟩ := h.variance_units p
  exact ⟨μ.map (fun ω => u • ω), T, hT⟩

theorem every_subsequential_limit_is_non_gaussian_qft (ν : CriticalState) (p : NormalizationTest)
    (a : ℕ → ℝ) (μ : FieldLaw) (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ R : WightmanFamily 2, IsNonGaussianQFTLimit ν p a μ R := by
  obtain ⟨hn, z, hw⟩ := IsingI.variance_as_weak_limit (ν := ν) h
  obtain ⟨R, hR⟩ := IsingI.every_subsequential_limit_is_non_gaussian_qft ν a z μ h.1 hw hn
  exact ⟨R, IsingI.variance_qft h hR.reconstruction, hR.marginal, hR.negative, hR.truncated⟩

end QFTModel.Ising3D.QuantumFieldTheory

namespace QFTModel.Ising3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology

theorem exists_unique_critical_free_state :
    ∃! ν : ProbabilityMeasure SpinConfiguration, IsFreeBoundaryState criticalBeta ν :=
  IsingI.exists_unique_critical_free_state

-- Both the historical and current libraries define this Borel space.
-- Keep the instance in the statement identical to the reference declaration.
theorem critical_magnetization (ν : CriticalState) :
    (∀ a : ℝ, 0 < a → IsMagnetizationAtMesh a) ∧
    ∀ p : NormalizationTest,
      (∀ a : ℝ, 0 < a →
        Integrable (fun σ => (rawMagnetization a σ p.test) ^ 2) ν.val.toMeasure) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < normalization ν p a ∧
        @Measurable SpinConfiguration TemperedField _
          QFTModel.Ising3D.instMeasurableSpaceTemperedField (normalizedMagnetization ν p a) ∧
          IsVarianceNormalized p (normalizedFieldLaw ν p a) :=
  IsingI.critical_magnetization ν

theorem four_point_comparison (ν : CriticalState) :
    ∃ c > (0 : ℝ), ∀ x : Fin 4 → Site,
      let P := minimumPairingProduct ν x
      let J := -spinFourthCumulant ν x / 2
      c * P ≤ J ∧ J ≤ P :=
  IsingI.four_point_comparison ν

theorem fourth_cumulant_gap (ν : CriticalState) (f : Fin 4 → NormalizationTest) :
    ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν a f :=
  IsingI.fourth_cumulant_gap ν f

end QFTModel.Ising3D.StatisticalMechanics
