module

public import UniqueCFT.Model.Report.Spatial.ArcStationary
public import UniqueCFT.Model.Report.Null.PairLimit

/-! Finite complex test of the Ward balance on the pair kernel of
the actual stationary mark. The observation and transfer are chosen
before the test homomorphism. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel)
open _root_.UniqueCFT.Rigidity.Arc (RealJet)
open scoped Classical TensorProduct RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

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

def ArcBalance : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base), coefficient b.residue.toLinearMap z = 0 →
    Arc.taylorValue b z L.germ.drift = 0 →
    ∀ (F : L.ArcFamily hμ hcf hL hr b z) (ℓ : Arc.Local A P.menu.A →ₗ[A] A)
      (H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A),
      L.ArcLaw b z ℓ → Profile.PairLimit ℓ F.pairSection F.pairTransfer n Profile.unitPoint H →
      ∀ t ≤ b.order-1, ∀ ψ : A →ₐ[ℝ] RealJet t, ∀ u v,
        ψ (H (F.scalarStep u) v) = ψ (H u (F.scalarStep v))

theorem arc_pair {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z) :
    ∃ (ℓ : Arc.Local A P.menu.A →ₗ[A] A)
      (H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A),
      L.ArcLaw b z ℓ ∧ Profile.PairLimit ℓ F.pairSection F.pairTransfer n Profile.unitPoint H := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  exact F.stationary_pair L.action (L.arc_code b z hz) he L.spectral.odd hspin hcube

end UniqueCFT.Report.Radial.CubeChart
end
