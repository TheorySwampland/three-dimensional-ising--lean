module

public import UniqueCFT.Model.Report.Profile.OuterBound
public import UniqueCFT.Model.Report.Spatial.ArcStationary

/-! The full terminal radial channel of an actual stationary arc
has an integrable remote bound in the inserted point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel level)
open _root_.UniqueCFT.Rigidity.Arc (RealJet TangentJet inducedGroup inducedSpace)
open _root_.UniqueCFT.Rigidity.Profile (Config separation)
open scoped Classical TensorProduct RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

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
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0) (F : L.ArcFamily hμ hcf hL hr b z)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} (hℓ : L.ArcLaw b z ℓ)

include hz hℓ

theorem arc_outer_bound (l : A →ₗ[ℝ] ℝ) {e : ℝ} {S : Set (Config ι)}
    (he : 3 ≤ e) (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) :
    ∃ c R M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ y ∈ S, ∀ u : Rigidity.Profile.Vector, R < ‖u‖ →
      ‖Rigidity.Profile.kernel n (Profile.realCoupling F (Profile.outerLevel e))
        (Profile.realTable F ℓ l (Profile.outerLevel e)) (Rigidity.Profile.extend y u)‖ ≤
        M / ‖u‖^(3+c) :=
  Profile.outer_bound F (L.arc_code b z hz) (L.arc_admissible b z).2.1
    (L.arc_matches b z) L.spectral.odd hℓ l he hS hδ

end UniqueCFT.Report.Radial.CubeChart
end
