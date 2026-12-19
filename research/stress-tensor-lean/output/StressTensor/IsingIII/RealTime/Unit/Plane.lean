module

public import StressTensor.IsingIII.RealTime.Unit.Main
public import UniqueCFT.Conformal.Spectrum.Actual

/-! The original GNS vectors as plane readings on the variance sample space.
The same unitary identifies the vacuum and every heat compression. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Unit.Model

open MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

def identification :
    GNS.space R ≃ₗᵢ[ℂ] Entropy.Planar.Space Coupling.globalGerm (Probe.law μ p).toMeasure :=
  M.J.trans (Wick.identification hμ M.reconstruction)

theorem identification_apply (x : GNS.space R) :
    M.identification hμ x = Wick.identification hμ M.reconstruction (M.J x) := rfl

theorem identification_vacuum :
    M.identification hμ (GNS.vacuum R) =
      Entropy.Planar.vacuum Coupling.globalGerm (Probe.law μ p).toMeasure := by
  rw [M.identification_apply, M.vacuum, Wick.identification_vacuum]

/-- Translation to a signed time on the full probability space, before
any conditional expectation. -/
def receiveIso (t : ℝ) : GNS.space R →ₗᵢ[ℂ] Lp ℂ 2 (Probe.law μ p).toMeasure :=
  (Wick.sampleShift hμ t).comp ((Wick.plane (Probe.law μ p)).subtypeₗᵢ.comp
    (M.identification hμ).toLinearIsometry)

theorem receiveIso_apply (t : ℝ) (x : GNS.space R) :
    M.receiveIso hμ t x = Wick.sampleShift hμ t (M.identification hμ x).val := rfl

def receiving (t : ℝ) (x : GNS.space R) := M.receiveIso hμ t x

theorem receiving_norm (t : ℝ) (x : GNS.space R) :
    ‖M.receiving hμ t x‖ = ‖x‖ := (M.receiveIso hμ t).norm_map x

theorem project {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    M.identification hμ ((timeHeat R).T t x) =
      (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto (M.receiving hμ t x) := by
  rw [M.identification_apply, M.heat ht]
  exact Wick.project hμ M.reconstruction ht (M.J x)

theorem transfer :
    Diamond.Domain.Magnetic.Plane.Transfer (timeHeat R) (M.identification hμ) (M.receiving hμ) :=
  ⟨fun _ ht => M.project hμ ht.1.le, fun t _ x => (M.receiving_norm hμ t x).le⟩

end StressTensor.IsingIII.RealTime.Unit.Model
end
