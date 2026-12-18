module

public import StressTensor.Reduction
public import StressTensor.Continuity
public import StressTensor.Agreement.Construction
public import StressTensor.Ward.Criterion
import StressTensor.Trace
import StressTensor.Primary.Main
import StressTensor.PrimaryShift.Main
import StressTensor.Pointwise.Main

/-! Reduction on the fixed model. The only hypotheses below beyond the
magnetic witness concern the microscopic limit, an exterior second moment,
a contact estimate, a signed moving pair and a displacement error.
In particular no auxiliary continuum stress or Ward law is posited. -/

@[expose] public section
namespace StressTensor

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {K : MixedKernel} {c : ℝ}

/-- Joint primary covariance follows from a single nonzero magnetic
pair coefficient in the given background. -/
theorem primary_of_fusion (h : IsMagneticCFTLimit ν z μ R Δ)
    (hm : MovingLimit ν z ℓ K) (hb : Contact.PredictionBound ν ℓ)
    (hc : c ≠ 0) (hf : Primary.Fusion Δ K c) : IsPrimary Δ K :=
  Primary.primary hc (symmetric_traceless hm.separated) hm.regular
    (magnetic_covariant h hm.separated) (PrimaryShift.small h hm.separated hb) hf

/-- Construct the insertion by deleting inner magnetic legs and putting
them back after the mesh limit. The same lattice polynomial determines its
separated and contact parts. The conclusion has the v2 realization type. -/
theorem realization_of_estimates (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hm : MovingLimit ν z ℓ K)
    (hb : Contact.PredictionBound ν ℓ) (hd : Agreement.DyadicBound ν z ℓ)
    (hw : Ward.IsLatticeBalance ν z Δ ℓ) (hc : c ≠ 0) (hf : Primary.Fusion Δ K c) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C := by
  have hs := (Agreement.construct h hm.separated hb hd).1
  have hp := primary_of_fusion h hm hb hc hf
  exact realization_of_limits h hℓ (T := Agreement.insertion K) hm hs
    ((Ward.ward_iff_balance h.1 hs).mpr hw) (Pointwise.smooth hm hp) hp

end StressTensor
