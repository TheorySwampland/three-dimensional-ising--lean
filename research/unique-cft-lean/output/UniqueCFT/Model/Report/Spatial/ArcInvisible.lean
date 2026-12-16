module

public import UniqueCFT.Model.Report.Spatial.ArcInsertion
public import UniqueCFT.Model.Report.Null.DensityLower
public import UniqueCFT.Lattice.Report.Arc.Far.Bounds

/-! The gain score at the origin vanishes under every centered
resampling. Consequently the projected density equation applies to
the very insertion obtained by differentiating the chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)

include hz hf

theorem arcInsertion_invisible :
    L.arcInsertion b c δ z ∈ Resampling.extended c w a
      (L.arcInput c (δ.project.toLinearMap.rTensor _ z)) := by
  have h := L.arc_solved b z hz
  have hs := h.project c δ.project
  have hw := (L.arc_word b z hz hf).project h c δ.project
  apply Far.finite_early (m := 0)
  intro k _
  have he := Differential.project_insertion (D := δ) hs hw (zero_box k) (unit B P.menu.A)
  rw [L.arcInput_project b c δ.project z hz,L.arcReading_project b c δ.project z hz] at he
  exact he

variable {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Lift.Local L.state.K R) (hr : R < 1/2)
    (F : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z))
    {V : Local B P.menu.A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hV : Ratio w a V (δ.dot.rTensor _ (L.arcInput b z)))
    (hT : Ratio w a (transported n (L.arcReverse c (δ.project.toLinearMap.rTensor _ z))
      V (L.arcInsertion b c δ z)) (δ.dot.rTensor _ (L.arcInput b z)))

include hV hT

theorem arc_lower_of_transport
    (hflip : V = (tableSpin P.menu.flip).baseChange B V)
    (hG : ∀ d, V = (Cube.action.reading L.action.act d).baseChange B V)
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ) (hzero : ℓ V = 0)
    (d : ℝ) (hd : d < 3) :
    (F.marker d).L V = 0 := by
  obtain ⟨_,he,hs,hc⟩ := L.arc_admissible c (δ.project.toLinearMap.rTensor _ z)
  exact F.density_lower L.action L.spectral.odd he hs hc
    (L.arc_solved c _ (L.projected_origin b c δ.project z hz))
    (L.arcInsertion_invisible b c δ z hz hf) hV hT hflip hG hℓ hzero d hd

theorem arc_three_of_transport :
    levelProject hμ hcf B 3 ((F.marker 3).L V) =
      (n:B)^3 • levelProject hμ hcf B 3 ((F.marker 3).C ((F.marker 3).L V)) := by
  obtain ⟨_,he,hs,hc⟩ := L.arc_admissible c (δ.project.toLinearMap.rTensor _ z)
  exact F.density_three L.action L.spectral.odd he hs hc
    (L.arc_solved c _ (L.projected_origin b c δ.project z hz))
    (L.arcInsertion_invisible b c δ z hz hf) hV hT

end UniqueCFT.Report.Radial.CubeChart
end
