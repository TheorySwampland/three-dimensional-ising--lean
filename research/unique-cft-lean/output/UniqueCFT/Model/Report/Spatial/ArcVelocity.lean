module

public import UniqueCFT.Model.Report.Spatial.ArcVector
public import UniqueCFT.Lattice.Report.Arc.MarkedFixed

/-! The physical tangent reading is a symmetric level-three vector
fixed by the volume-corrected transfer. Its logarithmic velocity
vanishes for every order of the generator polynomial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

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
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    (G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {V : Local B P.menu.A}
    (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ d, V = (Cube.action.reading L.action.act d).baseChange B V)

include hz hflip

include hG in
omit [FiniteDimensional ℝ A] in
theorem arc_density_included :
    levelInclude hμ hcf B 3 (levelProject hμ hcf B 3 ((G.marker 3).L V)) =
      (G.marker 3).L V := by
  obtain ⟨_,he,hs,hc⟩ := L.arc_admissible c (δ.project.toLinearMap.rTensor _ z)
  exact mark_reading_energy hμ hcf L.state.fixed L.state.sound L.state.eligible
    L.state.stationary hL hr C.ratio (G.marker 3) (G.normalized 3)
    L.action L.spectral.odd (G.invisible 3) (G.reverse 3) he hs hc
    (L.arc_solved c _ (L.projected_origin b c δ.project z hz)) V hflip hG

include hf hV

theorem arc_density_fixed :
    let v := levelProject hμ hcf B 3 ((G.marker 3).L V)
    v = (n:B)^3 • G.pairTransfer v :=
  (L.arc_mark_fixed hμ hcf hL hr b c δ z hz hf G hV hflip).symm

theorem arc_density_velocity (m : ℕ) :
    let _ := inducedGroup (Mark B ↥(scalarLevel hμ hcf))
    let _ := inducedSpace (Mark B ↥(scalarLevel hμ hcf))
    let v := levelProject hμ hcf B 3 ((G.marker 3).L V)
    Rigidity.Ward.generator (Real.log n) m
      (markedStep (H := ↥(scalarLevel hμ hcf)) n G.pairTransfer.toLinearMap) v = 0 :=
  marked_fixed (H := ↥(scalarLevel hμ hcf)) (C := G.pairTransfer.toLinearMap)
    (L.arc_density_fixed hμ hcf hL hr b c δ z hz hf G hV hflip) m

end UniqueCFT.Report.Radial.CubeChart
end
