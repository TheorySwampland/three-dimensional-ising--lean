module

public import UniqueCFT.Model.Report.Spatial.ArcBalance
public import UniqueCFT.Lattice.Report.Profile.PairReciprocity
public import UniqueCFT.Lattice.Report.Profile.ManyLimit
public import UniqueCFT.Lattice.Report.Arc.JetDifferential

/-! The two marked positions needed for the real pairing test. The
slots themselves range over the full real form of a complex jet.
The Ward generator is taken at the degree-three unipotent step. -/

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

def ArcWard : Prop :=
  ∀ (t : ℕ) (z : RealJet t ⊗[ℝ] L.germ.Base),
    coefficient (RealJet.base t).residue.toLinearMap z = 0 →
    Arc.taylorValue (RealJet.base t) z L.germ.drift = 0 →
    ∀ (F : L.ArcFamily hμ hcf hL hr (RealJet.base t) z)
      (ℓ : Arc.Local (RealJet t) P.menu.A →ₗ[RealJet t] RealJet t),
      L.ArcLaw (RealJet.base t) z ℓ →
      ∃ K : Rigidity.Ward.Kernel (Fin 2) (RealJet t ⊗[ℝ] ↥(scalarLevel hμ hcf)) (RealJet t),
        Profile.ManyLimit ℓ F.pairSection F.pairTransfer n
          (Rigidity.Ward.pairAt Profile.unitPoint) (K (Rigidity.Ward.pairAt Profile.unitPoint)) ∧
        Profile.WardStep (Real.log n) (t+1) F.scalarStep K

end UniqueCFT.Report.Radial.CubeChart
end
