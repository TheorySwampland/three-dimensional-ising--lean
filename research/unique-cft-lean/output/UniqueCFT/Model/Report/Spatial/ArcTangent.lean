module

public import UniqueCFT.Model.Report.Spatial.ArcVector

/-! The marked tangent of a stationary arc, with no chosen density
as input. For every symmetric representative the full level-three
mark is the inclusion of that same vector. -/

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

include hz hV hflip in
theorem arc_full_mark (hG : ∀ g, V = (Cube.action.reading L.action.act g).baseChange B V) :
    levelInclude hμ hcf B 3
      (F.planeRead L.action L.chart (δ.dot.rTensor _ (L.germ.arcPoint b z))) =
      (F.marker 3).L V := by
  let y := δ.project.toLinearMap.rTensor _ z
  have S := L.arc_solved c y (L.projected_origin b c δ.project z hz)
  obtain ⟨_,he,hs,hg⟩ := L.arc_admissible c y
  rw [L.arc_tangent_mark hμ hcf hL hr b c δ z hz F hV]
  exact mark_reading_energy hμ hcf L.state.fixed L.state.sound L.state.eligible
    L.state.stationary hL hr C.ratio (F.marker 3) (F.normalized 3) L.action L.spectral.odd
    (F.invisible 3) (F.reverse 3) he hs hg S V hflip hG

include hz hf in
theorem arc_tangent_fixed :
    let u := F.planeRead L.action L.chart (δ.dot.rTensor _ (L.germ.arcPoint b z))
    (n:B)^3 • F.pairTransfer u = u := by
  obtain ⟨ℓ,hℓ⟩ := L.arc_stationary_of_family hμ hcf hL hr c _
    (L.projected_origin b c δ.project z hz) F
  obtain ⟨U,hU,hs,_⟩ := L.arc_scalar b c δ z hz hf hℓ
  exact L.arc_pair_fixed hμ hcf hL hr b c δ z hz hf F hU hs

end UniqueCFT.Report.Radial.CubeChart
end
