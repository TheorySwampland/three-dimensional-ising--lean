module

public import StressTensor.IsingIII.OPE.Calibration
import StressTensor.IsingIII.Moving.Identity
import StressTensor.Primary.Similarity

/-! Transfer the calibrated law using equality of separated readings.
The magnetic endpoints need only avoid the background for small positive s. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE

open Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- Every realization in the given magnetic units has the same
half-separation fusion law with its own two-point coefficient. -/
theorem fusion_of_stress (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    Primary.Fusion Δ T.kernel (-(3 * Δ) / (Real.pi * C)) := by
  obtain ⟨r,hrD,hrF,U,D,_,hU,hfu⟩ := calibrated_fusion h
  obtain ⟨_,hcoeff,hK⟩ := Moving.identity_of_stress h ⟨hrD,hrF⟩ hℓ hU hT
  subst D
  intro k m x y p hs A e f he hf hef
  have ht := hfu x y p hs A e f he hf hef
  rw [Primary.head, hK _ _ hs] at ht
  refine ht.congr' ?_
  filter_upwards [Primary.pair_separated hs he, Primary.pair_separated hs hf] with s hse hsf
  simp only [Primary.pair, sub_sub_sub_cancel_right, hK _ _ hse A, hK _ _ hsf A]

end StressTensor.IsingIII.OPE
