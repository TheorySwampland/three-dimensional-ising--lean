module

public import UniqueCFT.Model.Report.Spatial.ArcBelow
public import UniqueCFT.Model.Report.Null.LevelTransfer
public import UniqueCFT.Model.Report.Null.PairFamily

/-! The inserted tangent and the analytic tangent have the same
degree-three coefficient. Its propagation, including the cell volume,
is the identity on this vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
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
    (F : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {V : Local B P.menu.A} (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)

omit [FiniteDimensional ℝ B] [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
  [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem arc_embed_dot :
    L.chart.embedArc ((L.chart.plane L.action).subtype.baseChange B
      (δ.dot.rTensor _ (L.germ.arcPoint b z))) = δ.dot.rTensor _ (L.arcInput b z) := by
  rw [arcInput,L.chart.embed_component,arcVector]
  apply congrArg L.chart.embedArc
  generalize L.germ.arcPoint b z = v
  induction v using TensorProduct.inductionOn with
  | tmul r y => rw [LinearMap.rTensor_tmul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,LinearMap.rTensor_tmul]
  | add v y hv hy => rw [map_add,map_add,map_add,map_add,hv,hy]

include hz hV

theorem arc_tangent_mark :
    F.planeRead L.action L.chart (δ.dot.rTensor _ (L.germ.arcPoint b z)) =
      levelProject hμ hcf B 3 ((F.marker 3).L V) := by
  let y := δ.project.toLinearMap.rTensor _ z
  have S := L.arc_solved c y (L.projected_origin b c δ.project z hz)
  obtain ⟨_,he,hs,hg⟩ := L.arc_admissible c y
  have ht := projected_posterior_shift_energy hμ hcf L.state.fixed L.state.sound L.state.eligible
    L.state.stationary hL hr C.ratio (F.marker 3) (F.normalized 3) L.action L.spectral.odd
    (F.invisible 3) (F.reverse 3) he hs hg S (F.continuous 3)
  have hu := physical_unit hμ hcf L.state.fixed L.state.sound L.state.eligible L.state.stationary
    hL hr C.ratio (F.marker 3).toReadout (by norm_num) (F.reverse 3) S
  rw [LevelFamily.planeRead,LinearMap.comp_apply,L.chart.markChart_apply,L.arc_embed_dot]
  apply hV.descend (L := (levelProject hμ hcf B 3).comp (F.marker 3).L) _ ht
  rw [LinearMap.comp_apply,hu,map_zero]

include hf hflip

theorem arc_mark_fixed :
    F.scalarStep (levelProject hμ hcf B 3 ((F.marker 3).L V)) =
      levelProject hμ hcf B 3 ((F.marker 3).L V) := by
  let y := δ.project.toLinearMap.rTensor _ z
  have S := L.arc_solved c y (L.projected_origin b c δ.project z hz)
  obtain ⟨_,he,hs,hg⟩ := L.arc_admissible c y
  have hC := (mark_generators_energy hμ hcf L.state.fixed L.state.sound L.state.eligible
    L.state.stationary hL hr C.ratio (F.marker 3) (F.normalized 3) L.action L.spectral.odd
    (F.invisible 3) (F.reverse 3) he hs hg S).1
  rw [F.scalarStep_apply,← hC]
  exact (L.arc_density_three hμ hcf hL hr b c δ z hz hf F hV hflip).symm

theorem arc_pair_fixed :
    let u := F.planeRead L.action L.chart (δ.dot.rTensor _ (L.germ.arcPoint b z))
    (n:B)^3 • F.pairTransfer u = u := by
  intro u
  change F.scalarStep u = u
  rw [show u = _ from L.arc_tangent_mark hμ hcf hL hr b c δ z hz F hV]
  exact L.arc_mark_fixed hμ hcf hL hr b c δ z hz hf F hV hflip

end UniqueCFT.Report.Radial.CubeChart
end
