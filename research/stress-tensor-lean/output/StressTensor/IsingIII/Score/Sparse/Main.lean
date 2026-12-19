module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.Definition
import StressTensor.IsingIII.Score.Sparse.Construction
import StressTensor.IsingIII.Score.Sparse.Rare
import StressTensor.IsingIII.Score.Sparse.Scale
import StressTensor.IsingIII.Score.Sparse.Union

/-! A local counterexample on the original spin space. The activity
probability is smaller than the physical cell volume. Neither its
normalization nor any of the polynomial identities uses a uniform
bound on the weights. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse

open QFTInfra.Foundation MeasureTheory Filter
open StressTensor.IsingIII.Score.Sparse (rare exists_scale rangeOf sparseWeight
  groupSites_layout local_weight weight_mean weight_matches vanishes_of_rare)
open scoped Topology

/-- One mesh-dependent family works for every calibration. Each compact
stress test is exactly zero outside an event whose probability vanishes. -/
theorem exists_sparse_template (ν : CriticalState) :
    ∃ (r : ℝ → ℕ) (W : Weight), IsLocalWeight r W ∧
      (∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1) ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4) ∧
      ∀ ℓ : ℝ × ℝ, Matches ν ℓ r W ∧ Vanishes ν ℓ W := by
  obtain ⟨p, hp, hp', hub⟩ := rare ν
  obtain ⟨k, n, hk, ht, hr, he⟩ := exists_scale p hp hp'
  have hrare : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x,
      ν.val.toMeasure.real {σ | sparseWeight k n a σ x ≠ 0} ≤ a ^ 4 := by
    filter_upwards [he] with a ha x
    exact (hub (k a) (n a) x _ (groupSites_layout (k a) x)).trans ha
  exact ⟨rangeOf k n, sparseWeight k n, local_weight hr, weight_mean ν hk n,
    hrare, fun ℓ => ⟨weight_matches ν ℓ n ht, vanishes_of_rare ν ℓ hrare⟩⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse
