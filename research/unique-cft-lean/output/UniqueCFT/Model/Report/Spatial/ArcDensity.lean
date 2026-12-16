module

public import UniqueCFT.Model.Report.Spatial.ArcInsertion
public import UniqueCFT.Model.Report.Spatial.ArcLower
public import UniqueCFT.Model.Report.JetDensity
public import UniqueCFT.Model.Report.JetScalar

/-! A symmetric representative of the tangent of the reduced chart.
It transforms to another representative of that same tangent. The
gain contribution is evaluated at the projected stationary input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)

variable {W : Local B P.menu.A}

omit [FiniteDimensional ℝ B] in
theorem scalar_of_cube (hp : W = (tableSpin P.menu.flip).baseChange B W)
    (hg : ∀ d, W = (Cube.action.reading L.action.act d).baseChange B W)
    (h₀ : ℓ W = 0) : ScalarDensity ℓ P.menu.flip (L.action.act Cube.negative) W := by
  refine ⟨h₀,hp.symm,?_⟩
  rw [←Cube.action.relabel_inversion L.action.act Cube.negative Cube.motion_negative]
  exact (hg _).symm

include hz hf

include hℓ in
theorem arc_scalar :
    ∃ W : Local B P.menu.A, Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)) ∧
      W = (tableSpin P.menu.flip).baseChange B W ∧
      (∀ d, W = (Cube.action.reading L.action.act d).baseChange B W) ∧ ℓ W = 0 := by
  obtain ⟨hR,hq,_,hg⟩ := L.arc_admissible b z
  unfold ArcLaw at hℓ
  exact L.chart.arc_scalar b c δ (L.arcVector b z) (L.arc_point b z hz) L.input hq
    L.spectral.odd hR (L.arc_fixed b z hz hf).1 L.action hg ℓ hℓ.unit

theorem arc_transport (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hp : W = (tableSpin P.menu.flip).baseChange B W) :
    Ratio w a (transported n (L.arcReverse c (δ.project.toLinearMap.rTensor _ z)) W
      (L.arcInsertion b c δ z)) (δ.dot.rTensor _ (L.arcInput b z)) := by
  obtain ⟨hR,hq,_,_⟩ := L.arc_admissible b z
  have ht := L.chart.arc_transport b c δ (L.arcVector b z) (L.arc_point b z hz)
    L.input hq L.spectral.odd hR (L.arc_fixed b z hz hf).1 hW hp.symm
  unfold arcInsertion
  rw [← L.arc_lower_reverse b c δ.project z hz]
  exact ht

theorem arc_zero (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hp : W = (tableSpin P.menu.flip).baseChange B W) :
    RapidZero a (transported n (L.arcReverse c (δ.project.toLinearMap.rTensor _ z)) W
      (L.arcInsertion b c δ z) - W) :=
  (L.arc_transport b c δ z hz hf hW hp).sub hW

end UniqueCFT.Report.Radial.CubeChart
end
