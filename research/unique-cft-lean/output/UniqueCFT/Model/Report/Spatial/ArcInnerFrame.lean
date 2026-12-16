module

public import UniqueCFT.Model.Report.Spatial.ArcTransport
public import UniqueCFT.Model.Report.Spatial.ArcFamily
public import UniqueCFT.Model.Report.Null.InnerLegs
public import UniqueCFT.Model.Report.Null.PairAverageSub
public import UniqueCFT.Model.Report.Profile.InnerSymmetry
public import UniqueCFT.Lattice.Report.Arc.Contact.Coordinate

/-! The non-scalar part of the energy-three interior is negligible
after both transfer powers. The comparison uses a strictly symmetric
representative only for the intermediate finite cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc Filter
open _root_.UniqueCFT.Radial (scalarLevel level)
open scoped Classical TensorProduct Topology

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x) {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {V : Local B P.menu.A}
    (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hcube : ∀ d, V = (Cube.action.reading L.action.act d).baseChange B V)

include hz hV hflip hcube

theorem arc_inner_frame (d i j : ℕ) (u : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Tendsto (fun k : ℕ =>
      let X := Far.interior δ F.pairSection ((F.pairScale^(k+i+j)) u) V
        (taper C.ratio (k/(d+1)+i) 0)
      ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j)) (Profile.Frame.output G 3 X) -
      ((Profile.Frame.transfer G 3).toContinuousLinearMap^(k+i+j))
        (scalarFrame hμ hcf B (levelProject hμ hcf B 3 ((G.marker 3).L X)))) atTop (𝓝 0) := by
  let y := δ.project.toLinearMap.rTensor _ z
  have hy := L.projected_origin b c δ.project z hz
  obtain ⟨_,hp,hs,hg⟩ := L.arc_admissible b z
  obtain ⟨_,hp₀,hs₀,hg₀⟩ := L.arc_admissible c y
  have compare := Contact.interior_coord (A := A) (B := B) (Y := P.menu.A)
    (U := ↥(scalarLevel hμ hcf)) (H := ↥(level hcf.1 3))
    (Z := Profile.Frame B hμ hcf 3) (w := w) (a := a) (n := n)
    (V := V) (D := δ) (L := (G.marker 3).L)
    (q := L.arcInput b z) (r := L.arcInput c y) (b := b) C.ratio c
  refine compare (M := F.pairSection) (M' := F.pairAverage L.action)
    ?_ hp₀ hV ?_ ?_ ?_ (Profile.Frame.output G 3)
    (Profile.Frame.coord B hμ hcf 3).symm.toLinearMap ?_
    (levelProject hμ hcf B 3) (scalarFrame hμ hcf B) ?_
    (Profile.Frame.transfer G 3).toContinuousLinearMap F.pairScale d i j u
  · exact L.arcInput_project b c δ.project z hz
  · exact G.continuous 3
  · exact G.annihilates 3
  · exact F.pairAverage_sub L.action L.spectral.odd hp hs hg (L.arc_solved b z hz)
  · exact Profile.Frame.output_apply G 3
  exact Profile.inner_symmetric F G L.action (L.arc_code c y hy) hp₀
    L.spectral.odd hs₀ hg₀ δ V hflip.symm (fun g => (hcube g).symm)

end UniqueCFT.Report.Radial.CubeChart
end
