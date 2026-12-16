module

public import UniqueCFT.Model.Report.Spatial.ArcRise
public import UniqueCFT.Model.Report.Spatial.ArcProjectedRise
public import UniqueCFT.Model.Report.Spatial.ArcCommutator
public import UniqueCFT.Model.Report.Spatial.ArcInnerFrame

/-! Lift the simultaneous Ward law by one coefficient order on
the stationary physical arc. The same insertion and lower marker
family are used in the shell, the commutator, and the original
lattice response. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc Filter
open _root_.UniqueCFT.Radial (scalarLevel level)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (Config Grid site radialCut separation)
open Rigidity.Ward (generator Flux annulus Contact Split)
open scoped Classical TensorProduct Topology

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    (hu : L.state.PosteriorUnique)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0) (hf : taylorValue b z L.germ.drift = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    (hM : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(Null.localized P.menu.A))
      (F.marker 3).M = (G.marker 3).M)
    (hC : δ.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C = (G.marker 3).C)
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hΛ : L.ArcLaw b z Λ) (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)

include hu hz hf hM hC hΛ hℓ in

theorem arc_rise (hsep : ∀ u, δ.project u = 0 → δ.dot u = 0 → u = 0)
    (hlow : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nontrivial κ],
      Profile.WardFor (Real.log n) b.order G.scalarStep
        (Profile.markedKernel κ ℓ G.pairSection G.pairTransfer n)) :
    Profile.WardFor (Real.log n) b.order F.scalarStep
      (Profile.markedKernel ι Λ F.pairSection F.pairTransfer n) := by
  obtain ⟨W,hW,hflip,hcube,hzero⟩ := L.arc_scalar b c δ z hz hf hℓ
  have hv := L.scalar_of_cube hflip hcube hzero
  have hupp := L.arc_projected_rise (ι := ι) hμ hcf hL hr hu b c δ z hz hf F G hM hC
    hΛ hℓ hW hflip hcube hzero hsep hlow
  refine hupp ?_ ?_
  · exact L.arc_commutator hμ hcf hL hr b c δ z hz hf F G hM hC hℓ hW hv
  exact L.arc_inner_frame hμ hcf hL hr b c δ z hz F G hW hflip hcube

include hu in
theorem rise : L.Rise hμ hcf hL hr := by
  intro κ _ _ _ A' B' _ _ _ _ _ _ b' c' d z' hz' hf' F' G' hm hc Λ' ℓ' hΛ' hℓ' hs hw
  exact L.arc_rise (ι := κ) hμ hcf hL hr hu b' c' d z' hz' hf' F' G' hm hc hΛ' hℓ' hs hw

end UniqueCFT.Report.Radial.CubeChart
end
