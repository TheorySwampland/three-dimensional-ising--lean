module

public import StressTensor.Ward.Shear
public import StressTensor.Ward.Quadratic.Cancellation
public import StressTensor.Affine.Locality.Main
public import StressTensor.Contact.Shear

/-! The displacement estimate with all short-scale inputs discharged
at the critical state, followed by the Ward identity for any calibrated
cell family realizing the actual template. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox coarse affineCut)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- The common physical volume is chosen once before taking the two
limits. No hypothesis about separated tensors or their calibration is
used here. -/
theorem displacement (h : IsMagneticCFTLimit ν z μ R Δ)
    (o : Contact.Origin ν) (l ω δ τ θ : ℝ) (hr : Unit.Regime l ω δ τ)
    (hm : Contact.Margin o ω δ θ)
    (m : ℕ) (f : Fin m → RealTest) (hf : IsCompactFamily f)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) :
    ∃ b, (∀ a, 0 < a → Covers (physicalBox b a) a f) ∧
      Cancellation ν z Δ b f v ∧
      Vanishes (fun y a => grid ν z f b (physical (project (strain v))) y a -
        affineCut ν z (coarse ν ω y) (project (strain v)) f 0 a) := by
  have hraw := Affine.Locality.raw_local ν zero_lt_one zero_lt_one
  obtain ⟨r,_,_,hw,hc⟩ := Quadratic.exists_cancellation h hraw hf hv
  exact ⟨2*r, Quadratic.covers hw, hc, shear_zero h o hr.cutoff_pos
    (hm.noise hr.cutoff_lt_one) hf (project_test (strain_test hv)) (project_trace _) hw⟩

/-- Only the calibration of the observed shear and the smeared limit
of the corresponding lattice template remain as inputs. -/
theorem ward (h : IsMagneticCFTLimit ν z μ R Δ)
    (o : Contact.Origin ν) {l ω δ τ θ : ℝ} (hr : Unit.Regime l ω δ τ)
    (hm : Contact.Margin o ω δ θ) (hc : Contact.CoarseAgreement ν z ℓ ω)
    (hT : HasSmearedLimit ν z ℓ T) : HasWardIdentity μ Δ T := by
  apply ward_of_two_scale h hT hc.ward
  intro m f hf v hv
  obtain ⟨b,hb,hv',hs⟩ := displacement h o l ω δ τ θ hr hm m f hf v hv
  exact ⟨b,hb,hv',hc.shear hf (project_test (strain_test hv)) (project_trace _) hs⟩

end StressTensor.Ward
end
