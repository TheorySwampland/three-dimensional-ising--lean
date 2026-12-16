module

public import UniqueCFT.Model.Report.Spatial.ArcFamily
public import UniqueCFT.Model.Report.Null.FamilyLaw
public import UniqueCFT.Model.Report.Null.ReadIntegral

/-! The stationary functional of a physical arc and its real residue.
The unique invariant axis is normalized using the vacuum of the
same sphere as the positive-energy marks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Lift MeasureTheory
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)

def arcReverse : Module.End A (Arc.Local A P.menu.A) :=
  Arc.Posterior.reverse w a (L.arcInput b z) (L.arcReading b z)

def ArcLaw (ℓ : Arc.Local A P.menu.A →ₗ[A] A) : Prop :=
  StationaryLaw b w a (L.arcInput b z) (L.arcReverse b z) P.menu.flip
    (L.action.act Cube.negative) ℓ

variable (hz : coefficient b.residue.toLinearMap z = 0)

include hz

theorem arc_stationary_of_family (F : L.ArcFamily hμ hcf hL hr b z) :
    ∃ ℓ, L.ArcLaw b z ℓ := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.stationary (L.arc_code b z hz) he L.spectral.odd L.action hspin (hcube Cube.negative)

include hμ hcf hL hr in
theorem arc_stationary (hf : Arc.taylorValue b z L.germ.drift = 0) :
    ∃ ℓ, L.ArcLaw b z ℓ := by
  obtain ⟨F⟩ := L.arc_family hμ hcf hL hr b z hz hf
  exact L.arc_stationary_of_family hμ hcf hL hr b z hz F

theorem arc_integral (hu : L.state.PosteriorUnique)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} (hℓ : L.ArcLaw b z ℓ) (F : Arc.Local A P.menu.A) :
    b.residue (ℓ F) = ∫ X, (Null.read hμ hcf hL hr a
      (coefficient b.residue.toLinearMap F)).val X ∂L.state.μ.toMeasure :=
  field_residue hμ hcf L.state.sound L.state.eligible L.state.stationary hL hr
    (L.arc_code b z hz) (L.arc_matches b z) L.spectral.odd (L.arc_solved b z hz)
      (L.arc_unique hu b z hz) hℓ F

end UniqueCFT.Report.Radial.CubeChart
end
