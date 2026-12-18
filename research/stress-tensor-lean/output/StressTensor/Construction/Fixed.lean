module

public import StressTensor.Realization
public import StressTensor.Unit.Calibration
import StressTensor.Sign.Positive

/-! Close the two lattice units without a sign assumption. Both signs
are fixed after obtaining the normalized three-point measurement. -/

@[expose] public section
namespace StressTensor.Construction

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Measurement (shear symmetricProbe)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ c τ d f : ℝ} {ℓ : ℝ × ℝ} {K : MixedKernel}
    {p : NormalizationTest} {D : Joint.ShellData η} {L : ℝ → ℝ × ℝ}
    {P : Tensor → Unit.Cell}

theorem fixed (h : IsMagneticCFTLimit ν z μ R Δ)
    (hm : MovingLimit ν z ℓ K) (hb : Contact.PredictionBound ν ℓ)
    (hw : Ward.IsLatticeBalance ν z Δ ℓ) (hc : c ≠ 0) (hf : Primary.Fusion Δ K c) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C := by
  obtain ⟨C, hC, hT⟩ := signed_realization h hm hb hw hc hf
  have hp := Sign.positive_of_stress h hT
  refine ⟨ℓ, ⟨hp.1, hp.2, _, C, hC, hT⟩, ?_⟩
  rintro _ ⟨h₁,h₂,_,_,_,hr⟩
  exact unique_calibration h ⟨h₁,h₂⟩ hp hr hT

theorem signed (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hs : IsScaleCovariant η Δ)
    (hd : Joint.Strong ν p η z L D) (hk : Joint.Represents D K)
    (hu : Unit.CalibratedSigned ν z L K P τ ℓ)
    (hw : Ward.IsLatticeBalance ν z Δ ℓ) (hc : c ≠ 0) (hf : Joint.ShellFusion D Δ c) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C :=
  fixed h hu.moving hu.prediction hw hc (hd.fusion hl hs hk hf)

/-- A probe for each channel at scale R, together with the doubling
estimate, selects the same two units for every mixed configuration and
for the full displacement formula. -/
theorem from_cells (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hs : IsScaleCovariant η Δ)
    (hv : Joint.MagneticFamily ν p η z D.magnetic)
    (ht : Joint.StressAt ν p η L D.stress)
    (hc : c ≠ 0) (hf : Joint.ShellFusion D Δ c)
    (hP : Unit.Cell.Covariant P)
    (hd : (P shear).SignedEstimate ν z L .bond d)
    (he : (P (symmetricProbe 1)).SignedEstimate ν z L .face f)
    (hw : ∀ K ℓ, Joint.Represents D K →
      Unit.CalibratedSigned ν z L K P (min d f) ℓ → Ward.IsLatticeBalance ν z Δ ℓ) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C := by
  have hh : Joint.Strong ν p η z L D := Joint.strong_of_stress (D := D) ht hv
  obtain ⟨K, _, hk⟩ := hh.exists_kernel hl
  obtain ⟨ℓ,hu⟩ := Unit.calibrated_signed h.1 hl hh hk hP hd he
  exact signed h hl hs hh hk hu (hw K ℓ hk hu) hc hf

end StressTensor.Construction
