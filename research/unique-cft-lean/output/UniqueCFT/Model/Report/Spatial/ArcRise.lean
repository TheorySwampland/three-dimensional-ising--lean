module

public import UniqueCFT.Model.Report.Spatial.ArcOrder
public import UniqueCFT.Model.Report.Spatial.ArcLowerFamily
public import UniqueCFT.Model.Report.Spatial.ArcLower

/-! The single-order Ward step on physical markings. A separate
choice of the lower family is unnecessary in the induction hypothesis,
which treats every compatible marking at once. -/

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

def WardAscent : Prop :=
  ∀ t : ℕ, L.TangentWard hμ hcf hL hr t → L.AllWard hμ hcf hL hr (t+1)

def Rise : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (A B : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (d : Arc.Differential A B)
    (z : A ⊗[ℝ] L.germ.Base), coefficient b.residue.toLinearMap z = 0 →
    Arc.taylorValue b z L.germ.drift = 0 →
    ∀ (F : L.ArcFamily hμ hcf hL hr b z)
      (G : L.ArcFamily hμ hcf hL hr c (d.project.toLinearMap.rTensor _ z)),
      d.lowerMap (H := ↥(level hcf.1 3))
        (E := ↥(Null.localized P.menu.A)) (F.marker 3).M = (G.marker 3).M →
      d.lowerMap (H := ↥(level hcf.1 3))
        (E := ↥(level hcf.1 3)) (F.marker 3).C = (G.marker 3).C →
      ∀ (Λ : Arc.Local A P.menu.A →ₗ[A] A) (ℓ : Arc.Local B P.menu.A →ₗ[B] B),
        L.ArcLaw b z Λ → L.ArcLaw c (d.project.toLinearMap.rTensor _ z) ℓ →
        (∀ x, d.project x = 0 → d.dot x = 0 → x = 0) →
        (∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nontrivial κ],
          Profile.WardFor (Real.log n) b.order G.scalarStep
            (Profile.markedKernel κ ℓ G.pairSection G.pairTransfer n)) →
        Profile.WardFor (Real.log n) b.order F.scalarStep
          (Profile.markedKernel ι Λ F.pairSection F.pairTransfer n)

theorem kernel_ward_of_rise (h : L.Rise hμ hcf hL hr)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (d : Arc.Differential A B)
    (hs : ∀ x, d.project x = 0 → d.dot x = 0 → x = 0)
    (hl : L.LowerWard hμ hcf hL hr b c d b.order) :
    L.KernelWard hμ hcf hL hr b b.order := by
  intro ι _ _ _ z hz hf F Λ hΛ
  obtain ⟨G,hM,hC,_⟩ := L.arc_lower_family hμ hcf hL hr b c d z hz F
  have hy := L.projected_origin b c d.project z hz
  obtain ⟨ℓ,hℓ⟩ := L.arc_stationary_of_family hμ hcf hL hr c _ hy G
  refine h ι A B b c d z hz hf F G (hM 3) (hC 3) Λ ℓ hΛ hℓ hs ?_
  intro κ _ _ _
  exact hl κ z hz hf F G (hM 3) (hC 3) ℓ hℓ

theorem ward_ascent_of_rise (h : L.Rise hμ hcf hL hr) :
    L.WardAscent hμ hcf hL hr := by
  intro t
  exact L.kernel_ward_of_rise hμ hcf hL hr h (RealJet.base (t+1)) (TangentJet.base t)
    (RealJet.derivative t) (RealJet.derivative_joint t)

end UniqueCFT.Report.Radial.CubeChart
end
