module

public import UniqueCFT.Model.Report.Spatial.ArcBalance
public import UniqueCFT.Model.Report.Spatial.Relative
public import UniqueCFT.Model.Report.Null.BalancePairing
public import UniqueCFT.Model.Report.Profile.Residue

/-! The stationary law of the same chart and the unperturbed kernel
normalize the two-point form. Once the Ward balance is read in each
finite jet, the center therefore has a real relative field. -/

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

theorem arc_pair_residue (hu : L.state.PosteriorUnique)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    {H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A}
    (hℓ : L.ArcLaw b z ℓ)
    (hH : Profile.PairLimit ℓ F.pairSection F.pairTransfer n Profile.unitPoint H)
    (u v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    b.residue (H u v) = ⟪coefficient b.residue.toLinearMap u,
      coefficient b.residue.toLinearMap v⟫ := by
  have hi := mean_residue L.state.sound L.state.eligible L.state.stationary hL
    (L.arc_code b z hz) (L.arc_matches b z) L.spectral.odd (L.arc_solved b z hz)
    (L.arc_unique hu b z hz) hℓ
  exact Profile.PairLimit.residue hμ hcf L.state.fixed hL (b := b) (hb := C.ratio)
    (hC := F.pairTransfer_residue) (hJ := F.pair_residue) (hℓ := hi) hH u v

theorem pairing_of_balance (hu : L.state.PosteriorUnique)
    (hc : L.ArcBalance hμ hcf hL hr) :
    L.Pairing hμ hcf hL hr := by
  intro A _ _ _ b z hz hf F
  obtain ⟨ℓ,H,hℓ,hH⟩ := L.arc_pair hμ hcf hL hr b z hz F
  exact F.pairing_of_balance (H := H)
    (L.arc_pair_residue hμ hcf hL hr hu b z hz F hℓ hH)
    (hc A b z hz hf F ℓ H hℓ hH)

theorem relative_of_balance (hu : L.state.PosteriorUnique)
    (hc : L.ArcBalance hμ hcf hL hr) :
    ∃ B, B 0 = Rigidity.Arc.centerForm (L.center hμ hcf hL hr) ∧
      Rigidity.Relative B L.germ.drift :=
  L.relative_of_pairing hμ hcf hL hr (L.pairing_of_balance hμ hcf hL hr hu hc)

end UniqueCFT.Report.Radial.CubeChart
end
