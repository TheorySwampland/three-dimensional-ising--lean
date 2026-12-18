module

public import StressTensor.Joint.Spin
public import StressTensor.Lower.Magnetic
public import StressTensor.KernelScale.Unit
import UniqueCFT.Limit.TestChange
import UniqueCFT.Limit.Equivalence
import UniqueCFT.Field.Scale
import UniqueCFT.Conformal.ConverseTransfer

/-! The magnetic witness fixes a variance law for each probe. The same
law carries the conformal kernel, with its explicit two-point coefficient,
and every vanishing-mesh realization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint (probeScale)
open UniqueCFT.Transfer (Realization exists_realization)
open scoped Topology

def law (μ : FieldLaw) (p : NormalizationTest) : FieldLaw :=
  μ.map (fun ω => (probeScale μ p)⁻¹ • ω)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    (p : NormalizationTest)

include h

theorem dimension_pos : 0 < Δ := (Lower.Magnetic.of_witness h).positive

theorem probeScale_pos : 0 < probeScale μ p :=
  (UniqueCFT.full_weak_limit_scale h.1.1 h.2.1.nonzero p).1

theorem probeScale_limit :
    Tendsto (fun a => (z a : ℝ) * normalization ν p a) (𝓝[>] 0) (𝓝 (probeScale μ p)) :=
  (UniqueCFT.full_weak_limit_scale h.1.1 h.2.1.nonzero p).2

theorem full : IsFullScalingLimit ν p (law μ p) :=
  UniqueCFT.full_scaling_limit_of_weak h.1.1 h.2.1.nonzero p

theorem unique (hl : IsFullScalingLimit ν p η) : η = law μ p := by
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact UniqueCFT.eq_of_full_scaling_limit (full h p)
    (hl.isSubsequentialScalingLimit (a := a) ⟨ha, ht⟩)

theorem scale : IsScaleCovariant (law μ p) Δ :=
  UniqueCFT.scale_covariant_rescale h.2.2.1.1 _

/-- Record the power coefficient in the actual variance units. -/
theorem kernel :
    ∃ K, RepresentsSeparatedMoments (law μ p) K ∧ IsConformallyCovariant Δ K ∧
      Lower.PairPower K Δ ((probeScale μ p)⁻¹ ^ 2) := by
  obtain ⟨K,hK,hc,hu⟩ := h.2.2.1.2
  refine ⟨_, hK.rescale (probeScale μ p)⁻¹, UniqueCFT.conformal_covariant_rescale hc _, ?_⟩
  intro x y hxy
  dsimp only
  rw [hu x y hxy, mul_comm]

theorem conformal : IsConformalField (law μ p) Δ := by
  obtain ⟨K,hK,hc,_⟩ := kernel h p
  exact ⟨scale h p,K,hK,hc⟩

theorem magnetic : Lower.Magnetic (law μ p) Δ := by
  obtain ⟨K,hK,_,hk⟩ := kernel h p
  exact ⟨scale h p, dimension_pos h, K, _, hK, hk,
    pow_pos (inv_pos.mpr (probeScale_pos h p)) _⟩

theorem realization {a : ℕ → ℝ} (ha : IsVanishingMesh a) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Realization ν p (a ∘ s) (law μ p)) :=
  exists_realization ((full h p).isSubsequentialScalingLimit ha)

theorem of_full (hl : IsFullScalingLimit ν p η) :
    IsConformalField η Δ ∧ Lower.Magnetic η Δ := by
  rw [unique h p hl]
  exact ⟨conformal h p, magnetic h p⟩

end StressTensor.Probe
end
