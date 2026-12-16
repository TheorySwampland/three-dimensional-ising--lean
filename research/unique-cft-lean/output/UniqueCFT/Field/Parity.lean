module

public import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition
import IsingI.LawUnique
import NonzeroQFT.OddMoment
import NonzeroQFT.Magnetization

/-! Spin-flip symmetry in law. Push the free-state symmetry through the
signed lattice sum, then pass to every weak limit in its own units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (globalSpinFlip isMagnetizationAtMesh)
open scoped Topology

/-- The law is unchanged by simultaneously negating every field evaluation. -/
def SpinFlipInvariant (μ : FieldLaw) : Prop :=
  μ = μ.map (fun ω : TemperedField => (-1 : ℝ) • ω)

variable {μ : FieldLaw} {ν : CriticalState} {a : ℕ → ℝ} {n : ℕ}

/-- Spin reversal negates the distribution-valued lattice sum. -/
private theorem rawMagnetization_spin_flip (a : ℝ) (σ : SpinConfiguration) :
    rawMagnetization a (globalSpinFlip σ) = -rawMagnetization a σ := by
  unfold rawMagnetization
  rw [← tsum_neg]
  apply tsum_congr
  intro i
  have hv : spinValue (globalSpinFlip σ) i = -spinValue σ i := by
    cases h : σ i <;> norm_num [spinValue, globalSpinFlip, h]
  rw [spinAtom, spinAtom, hv, mul_neg, neg_smul]

/-- Every deterministic multiplier respects the zero-field symmetry. -/
theorem scaled_law_spin_flip (ν : CriticalState) {a : ℝ}
    (ha : IsMagnetizationAtMesh a) (c : ℝ) :
    SpinFlipInvariant (ν.val.map (fun σ => c • rawMagnetization a σ)) := by
  let f := fun σ => c • rawMagnetization a σ
  have hf : Measurable f := (continuous_const_smul c).measurable.comp ha.2
  have hg : Measurable globalSpinFlip :=
    Measurable.of_eval fun x =>
      (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply x)
  have hflip : ν.val.map globalSpinFlip = ν.val :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.map_globalSpinFlip ν.property
  change ν.val.map f = (ν.val.map f).map (fun ω => (-1 : ℝ) • ω)
  calc
    _ = (ν.val.map globalSpinFlip).map f := by rw [hflip]
    _ = _ := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hf hg, Measure.map_map (continuous_const_smul _).measurable hf]
      simp only [Function.comp_def, f, rawMagnetization_spin_flip, smul_neg]
      congr 1
      funext σ
      exact (neg_one_smul ℝ (c • rawMagnetization a σ)).symm

/-- Weak convergence alone preserves the symmetry, including for the zero law. -/
theorem spin_flip_of_tendsto {X : ℕ → FieldLaw} (ht : Tendsto X atTop (𝓝 μ))
    (h : ∀ᶠ j in atTop, SpinFlipInvariant (X j)) : SpinFlipInvariant μ := by
  apply IsingI.law_limit_unique ht
  have hc : Continuous (fun ω : TemperedField => (-1 : ℝ) • ω) := continuous_const_smul _
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous X μ ht hc).congr'
    (h.mono fun _ he => Eq.symm he)

/-- No choice of positive deterministic field units can break spin symmetry. -/
theorem spin_flip_of_weak_limit (h : IsWeakSubsequentialLimit ν μ) : SpinFlipInvariant μ := by
  obtain ⟨a, z, _, ha, ht⟩ := h
  exact spin_flip_of_tendsto ht (ha.mono fun j hj => scaled_law_spin_flip ν hj (z (a j)))

/-- Variance-normalized weak limits inherit spin symmetry. -/
theorem spin_flip_of_scaling_limit {p : NormalizationTest}
    (h : IsSubsequentialScalingLimit ν p a μ) : SpinFlipInvariant μ :=
  spin_flip_of_tendsto h.2 (Eventually.of_forall fun j =>
    scaled_law_spin_flip ν (isMagnetizationAtMesh (h.1.1 j)) (normalization ν p (a j))⁻¹)

/-- Odd-order mixed moments vanish under spin reversal. -/
theorem SpinFlipInvariant.odd_moment (hf : SpinFlipInvariant μ) (hn : Odd n)
    (f : Fin n → RealTest) : mixedMoment μ f = 0 := by
  have he := (congrArg (fun η => mixedMoment η f) (show μ = _ from hf)).trans
    (mixedMoment_rescale μ (-1) f)
  rw [hn.neg_one_pow, neg_one_mul] at he
  linarith

/-- Smooth representatives of odd moments vanish pointwise at distinct insertions. -/
theorem SpinFlipInvariant.odd_kernel (hf : SpinFlipInvariant μ)
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K) (hn : Odd n)
    {x : Config 2 n} (hx : Function.Injective x) : K n x = 0 := by
  have he := hK.eq_of_rescale hK (-1) hf hx
  rw [hn.neg_one_pow, neg_one_mul] at he
  linarith

end UniqueCFT
end
