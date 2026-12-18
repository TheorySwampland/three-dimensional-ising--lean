module

public import StressTensor.Joint.Limit
public import StressTensor.Joint.Multilinear
public import StressTensor.Unit.Transfer

/-! Assemble the separated mixed kernel in the original comparator type.
The only new model-specific input is strong convergence in each single
slot. Lattice units may vary throughout the construction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ} {D : ShellData μ}
    {K : MixedKernel} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}

/-- The shell representation of the separated moments. This is stated
at all admissible radii, including configurations with either species
absent. No value on a collision diagonal is prescribed. -/
def Represents (D : ShellData μ) (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (ρ : ℝ), 0 < ρ → Apart (Sum.elim x y) ρ →
      K k m x y A = D.moment x y A ρ

theorem Strong.represents (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hK : Unit.MovingScaleLimit ν z L K) : Represents D K := by
  intro k m x y hs A ρ hρ hxy
  exact tendsto_nhds_unique (hK k m x y hs A (StressTensor.sample x) (StressTensor.sample y)
    (sample_tendsto fun _ ha => nearest x ha) (sample_tendsto fun _ ha => nearest y ha))
    (h.sample hl hρ hxy A)

theorem Strong.local_kernel (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (x : Config 2 k) (y : Config 2 m) :
    ∃ M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Tensor) ℝ,
      IsSeparated x y → ∀ (A : Fin k → Tensor) (ρ : ℝ), 0 < ρ → Apart (Sum.elim x y) ρ →
        M A = D.moment x y A ρ := by
  by_cases hs : IsSeparated x y
  · obtain ⟨ρ,hρ,hxy⟩ := apart_mixed hs
    obtain ⟨M,hM⟩ := multilinear_of_limit (h.sample hl hρ hxy)
    exact ⟨M, fun _ A r hr he => (hM A).trans (h.radius_independent hl hρ hxy hr he A)⟩
  exact ⟨0, fun hx => (hs hx).elim⟩

/-- An arbitrary finite collection of mixed insertions converges along
the full positive mesh. Nearest sites and the moving two-point test are
special cases of this convergence. -/
theorem Strong.exists_kernel (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ) :
    ∃ K : MixedKernel, Unit.MovingScaleLimit ν z L K ∧ Represents D K := by
  choose K hK using fun k m (x : Config 2 k) (y : Config 2 m) => h.local_kernel hl x y
  refine ⟨K, ?_, hK⟩
  intro k m x y hs A u v hu hv
  obtain ⟨ρ,hρ,hxy⟩ := apart_mixed hs
  rw [hK k m x y hs A ρ hρ hxy]
  exact h.moving hl hρ hxy A hu hv

/-- Fixing a limiting positive calibration retains the very same kernel
and every one of its separated shell representations. -/
theorem Strong.fixed (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    {ℓ : ℝ × ℝ} (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hL : Tendsto L atTop (𝓝 ℓ)) :
    ∃ K : MixedKernel, Unit.MovingScaleLimit ν z L K ∧ MovingLimit ν z ℓ K ∧ Represents D K := by
  obtain ⟨K,hK,he⟩ := h.exists_kernel hl
  exact ⟨K, hK, hK.fixed hℓ hL, he⟩

end StressTensor.Joint
end
