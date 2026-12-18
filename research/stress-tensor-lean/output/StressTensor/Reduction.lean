module

public import StressTensor.Moving
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.Calibration
import StressTensor.Center
import StressTensor.Trace
import StressTensor.Magnetic
import StressTensor.Conservation.Main
import StressTensor.Reflection.Positive
import StressTensor.TwoPoint.Main
import StressTensor.Charge.Main
import StressTensor.Spin.Main
import StressTensor.Agreement.Main
import UniqueCFT.Conformal.ConverseTransfer

/-! Reconstruction of the full challenge conclusion from a joint limit,
a Ward identity and regular primary kernels. In particular, the two lattice
calibrations are forced by the actual three-point function, independently of
any assertions about other ways of representing stress tensors. -/

@[expose] public section
noncomputable section
namespace StressTensor

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {K : MixedKernel}

/-- The magnetic slice of a candidate limit has exactly the specified
dimension, including inversion away from its pole. -/
theorem magnetic_covariant (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : HasSeparatedLimit ν z ℓ K) :
    IsConformallyCovariant Δ (magneticKernel K) := by
  obtain ⟨J, hr, hc, _⟩ := h.2.2.1.2
  exact UniqueCFT.conformal_covariant_congr hc fun _ _ hi => (magnetic_kernel_eq h hr hl hi).symm

/-- All fourteen properties for the very same insertion. -/
theorem stress_of_limits (h : IsMagneticCFTLimit ν z μ R Δ)
    (hm : MovingLimit ν z ℓ T.kernel) (hw : HasSmearedLimit ν z ℓ T)
    (hb : HasWardIdentity μ Δ T) (hs : IsSmoothOffDiagonal T.kernel) (hp : IsPrimary Δ T.kernel) :
    ∃ C : ℝ, 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C := by
  have hd : 0 < Δ := lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
    (dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1
  have hl := hm.separated
  have ht := symmetric_traceless hl
  have ha := Agreement.of_moving hw hm
  have h3 := Charge.of_primary h hw hb ha hl hp
  obtain ⟨C, hf⟩ := TwoPoint.exists_formula hp
  have h2 := hm.stress_pair hf
  exact ⟨C, stress_coefficient_pos hl h2 h3 hd,
    ⟨centered ν ℓ, hw, hb, traceless_with_contacts hw, hl, represents_magnetic h hl, ha, hs, ht,
      Conservation.conserved hl hp hs ht, hp, jointly_reflection_positive hl, h2, h3⟩⟩

/-- The original witnesses alone force uniqueness whenever a calibration
exists. Neither candidate is required to satisfy a stronger moving limit. -/
theorem unique_calibration (h : IsMagneticCFTLimit ν z μ R Δ)
    {r : ℝ × ℝ} {S : StressInsertion} {C D : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hr : 0 < r.1 ∧ 0 < r.2)
    (ht : IsStressEnergyTensor ν z μ Δ ℓ T C) (hs : IsStressEnergyTensor ν z μ Δ r S D) : ℓ = r :=
  calibration_unique (lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
    (dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1)
    hℓ hr ht.separatedLimit hs.separatedLimit ht.magneticThreePoint hs.magneticThreePoint

/-- No extra requirement is placed on a competing witness. -/
theorem realization_of_limits (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hm : MovingLimit ν z ℓ T.kernel)
    (hw : HasSmearedLimit ν z ℓ T) (hb : HasWardIdentity μ Δ T)
    (hs : IsSmoothOffDiagonal T.kernel) (hp : IsPrimary Δ T.kernel) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (U : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r U C := by
  obtain ⟨C, hc, ht⟩ := stress_of_limits h hm hw hb hs hp
  refine ⟨ℓ, ⟨hℓ.1, hℓ.2, T, C, hc, ht⟩, ?_⟩
  rintro r ⟨hr, hr', S, D, _, hs'⟩
  exact unique_calibration h ⟨hr, hr'⟩ hℓ hs' ht

end StressTensor
end
