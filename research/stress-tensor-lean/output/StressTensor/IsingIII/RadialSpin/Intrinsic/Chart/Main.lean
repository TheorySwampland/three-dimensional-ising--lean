module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Complex
public import StressTensor.IsingIII.RealTime.Unit.Plane

/-! The k unitary from the complex sphere of the probe law to the
physical Hilbert space of the original magnetic witness. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ : ℝ} {R : WightmanFamily 2} {z : ℝ → NormalizationFactor}

section Inversion

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- A single Kelvin realization for the whole transformation of the field. -/
def inversion : TemperedField ≃ᵐ TemperedField := (Kelvin.sample hμ hcf).choose

theorem inversion_self : (inversion hμ hcf).symm = inversion hμ hcf :=
  (Kelvin.sample hμ hcf).choose_spec.1

theorem inversion_preserving : MeasurePreserving (inversion hμ hcf) μ.toMeasure μ.toMeasure :=
  (Kelvin.sample hμ hcf).choose_spec.2.1

theorem inversion_reads : Kelvin.Reads μ Δ (inversion hμ hcf) :=
  (Kelvin.sample hμ hcf).choose_spec.2.2

theorem physicalSample_preserving :
    MeasurePreserving (kSample Δ (inversion hμ hcf)) μ.toMeasure μ.toMeasure :=
  kSample_preserving hμ (inversion_preserving hμ hcf) hcf.1

end Inversion

section Model

variable (M : RealTime.Unit.Model η R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law η p))
    (hcf : IsConformalField (Probe.law η p) Δ)

def toPhysicalWith : Sphere (Probe.law η p) ≃ₗᵢ[ℂ] GNS.space R :=
  (kComplex hμ (inversion_preserving hμ hcf) (inversion_reads hμ hcf)
    (inversion_self hμ hcf) hcf.1).trans (M.identification hμ).symm

theorem toPhysicalWith_identification (x : Sphere (Probe.law η p)) :
    M.identification hμ (toPhysicalWith M hμ hcf x) =
      kComplex hμ (inversion_preserving hμ hcf) (inversion_reads hμ hcf)
        (inversion_self hμ hcf) hcf.1 x :=
  (M.identification hμ).apply_symm_apply _

end Model

variable (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "probeModel" => RealTime.Unit.model h p

/-- The physical k unitary, with the probe and the mesh fixed before all
choices of tensor, window or configuration. -/
def toPhysical : Sphere (Probe.law η p) ≃ₗᵢ[ℂ] GNS.space R :=
  toPhysicalWith probeModel limitLaw (Probe.conformal h p)

theorem toPhysical_identification (x : Sphere (Probe.law η p)) :
    (probeModel).identification limitLaw (toPhysical h p ha x) =
      kComplex limitLaw (inversion_preserving limitLaw (Probe.conformal h p))
        (inversion_reads limitLaw (Probe.conformal h p))
        (inversion_self limitLaw (Probe.conformal h p)) (Probe.scale h p) x :=
  toPhysicalWith_identification _ _ _ _

theorem toPhysical_ae (x : Sphere (Probe.law η p)) :
    ((probeModel).identification limitLaw (toPhysical h p ha x)).val =ᵐ[(Probe.law η p).toMeasure]
      x.val ∘ kSample Δ (inversion limitLaw (Probe.conformal h p)) := by
  rw [toPhysical_identification]
  exact kComplex_ae _ _ _ _ _ _

theorem toPhysical_vacuum :
    toPhysical h p ha (embed (Radial.vacuum (Probe.law η p))) = GNS.vacuum R := by
  apply ((probeModel).identification limitLaw).injective
  rw [toPhysical_identification, kComplex_vacuum, RealTime.Unit.Model.identification_vacuum]

theorem toPhysical_embed (x : Space (Probe.law η p)) :
    ((probeModel).identification limitLaw (toPhysical h p ha (embed x))).val =
      complexVector (recordPull ℝ (physicalSample_preserving limitLaw (Probe.conformal h p)) x.val) := by
  rw [toPhysical_identification, kComplex_embed, kReal_val]

theorem toPhysical_project (x : Bulk (Probe.law η p)) :
    (probeModel).identification limitLaw
        (toPhysical h p ha ((complexSphere _).orthogonalProjectionOnto x)) =
      (Wick.plane (Probe.law η p)).orthogonalProjectionOnto
        (recordPull ℂ (physicalSample_preserving limitLaw (Probe.conformal h p)) x) := by
  rw [toPhysical_identification, kComplex_project]

theorem toPhysical_project_embed (x : Ambient (Probe.law η p)) :
    (probeModel).identification limitLaw
        (toPhysical h p ha (embed ((sphere _).orthogonalProjectionOnto x))) =
      (Wick.plane (Probe.law η p)).orthogonalProjectionOnto
        (complexVector (recordPull ℝ (physicalSample_preserving limitLaw (Probe.conformal h p)) x)) := by
  rw [toPhysical_identification, kComplex_project_embed]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
