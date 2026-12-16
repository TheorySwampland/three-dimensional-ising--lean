module

public import UniqueCFT.Model.Report.Spatial.ArcWard
public import UniqueCFT.Lattice.Report.Profile.Marked
public import UniqueCFT.Lattice.Report.Profile.WardFor

/-! Simultaneous order induction for the actual many-point kernels.
One family of lower markers is shared by all arities and by both
maps into the tangent algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel level)
open _root_.UniqueCFT.Rigidity.Arc (RealJet TangentJet)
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

def KernelWard {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (m : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (z : A ⊗[ℝ] L.germ.Base),
    coefficient b.residue.toLinearMap z = 0 →
    Arc.taylorValue b z L.germ.drift = 0 →
    ∀ (F : L.ArcFamily hμ hcf hL hr b z)
      (ℓ : Arc.Local A P.menu.A →ₗ[A] A),
      L.ArcLaw b z ℓ →
      Profile.WardFor (Real.log n) m F.scalarStep
        (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n)

def LowerWard {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (d : Arc.Differential A B) (m : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (z : A ⊗[ℝ] L.germ.Base),
    coefficient b.residue.toLinearMap z = 0 →
    Arc.taylorValue b z L.germ.drift = 0 →
    ∀ (F : L.ArcFamily hμ hcf hL hr b z)
      (G : L.ArcFamily hμ hcf hL hr c (d.project.toLinearMap.rTensor _ z)),
      d.lowerMap (H := ↥(level hcf.1 3))
        (E := ↥(Null.localized P.menu.A)) (F.marker 3).M = (G.marker 3).M →
      d.lowerMap (H := ↥(level hcf.1 3))
        (E := ↥(level hcf.1 3)) (F.marker 3).C = (G.marker 3).C →
      ∀ (ℓ : Arc.Local B P.menu.A →ₗ[B] B),
        L.ArcLaw c (d.project.toLinearMap.rTensor _ z) ℓ →
        Profile.WardFor (Real.log n) m G.scalarStep
          (Profile.markedKernel ι ℓ G.pairSection G.pairTransfer n)

def AllWard (t : ℕ) : Prop := L.KernelWard hμ hcf hL hr (RealJet.base t) (t+1)

def TangentWard (t : ℕ) : Prop :=
  L.LowerWard hμ hcf hL hr (RealJet.base (t+1)) (TangentJet.base t)
    (RealJet.derivative t) (t+2)

end UniqueCFT.Report.Radial.CubeChart
end
