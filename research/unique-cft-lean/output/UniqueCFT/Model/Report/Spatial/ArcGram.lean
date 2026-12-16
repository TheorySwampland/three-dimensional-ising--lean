module

public import UniqueCFT.Model.Report.Spatial.ArcPairing
public import UniqueCFT.Model.Report.Profile.ChannelPair
public import UniqueCFT.Model.Report.Null.PairMany

/-! Nondegeneracy at the unit pair for the physical marked kernel
of any finite local coefficient algebra. -/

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

theorem arc_gram (hu : L.state.PosteriorUnique)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z) {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : L.ArcLaw b z ℓ) (u v : A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (heq : ∀ y, Profile.markedKernel (Fin 2) ℓ F.pairSection F.pairTransfer n
        (Rigidity.Ward.pairAt Profile.unitPoint) ![u,y] =
      Profile.markedKernel (Fin 2) ℓ F.pairSection F.pairTransfer n
        (Rigidity.Ward.pairAt Profile.unitPoint) ![v,y]) : u = v := by
  obtain ⟨_,he,hspin,hcube⟩ := L.arc_admissible b z
  have hc := L.arc_code b z hz
  obtain ⟨H,hH⟩ := F.pair_limit L.action hc he L.spectral.odd hspin hcube hℓ
  have hm := F.pair_many L.action hc he L.spectral.odd hspin hcube hℓ _
    (Rigidity.Ward.pair_separated Profile.unitPoint_dot)
  exact Profile.PairLimit.separate (b := b)
    (K := Profile.markedKernel (Fin 2) ℓ F.pairSection F.pairTransfer n)
    hH (L.arc_pair_residue hμ hcf hL hr hu b z hz F hℓ hH) hm u v heq

end UniqueCFT.Report.Radial.CubeChart
end
