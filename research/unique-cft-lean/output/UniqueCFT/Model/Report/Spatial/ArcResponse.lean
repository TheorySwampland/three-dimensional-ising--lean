module

public import UniqueCFT.Model.Report.Spatial.ArcDensity
public import UniqueCFT.Lattice.Report.Arc.Expectation

/-! Stationary expectation response with the input, output, report
and coarse density all taken from a single zero of the reduced
physical drift. -/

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
    (hu : L.state.PosteriorUnique)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Differential A B) (z : A ⊗[ℝ] L.germ.Base)
    (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : taylorValue b z L.germ.drift = 0)
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (hℓ : L.ArcLaw c (δ.project.toLinearMap.rTensor _ z) ℓ)
    (hΛ : L.ArcLaw b z Λ)
    {W : Local B P.menu.A}
    (hW : Ratio w a W (δ.dot.rTensor _ (L.arcInput b z)))
    (hflip : W = (tableSpin P.menu.flip).baseChange B W)
    (hG : ∀ d, W = (Cube.action.reading L.action.act d).baseChange B W)
    (hzero : ℓ W = 0)

include hu hz hf hℓ hΛ hW hflip hG hzero

theorem arc_response (ha : Susceptible ℓ W)
    (hs : ∀ J, SpatialBound n (meanToMark ℓ) J ℓ P.menu.flip (L.action.act Cube.negative))
    (F : Local A P.menu.A) (l : B →ₗ[ℝ] ℝ) :
    l (δ.dot (Λ F)) = l (ℓ (δ.dot.rTensor _ F)) +
      ∑' i, l (ℓ (prod B P.menu.A (δ.project.toLinearMap.rTensor _ F)
        (shiftA B P.menu.A i W))) := by
  have h := L.arc_solved b z hz
  have hv := L.scalar_of_cube hflip hG hzero
  refine Posterior.expectation C.ratio L.spectral.odd h (L.arc_admissible b z).2.1
    hΛ (L.arc_unique hu b z hz) hW hv ha (L.lower_law b c δ.project z hz hℓ)
      ((L.arc_word b z hz hf).project h c δ.project)
      (L.lower_symmetricRows b c z hz δ.project hℓ) (L.insertion_scalar b c δ z hz hf hℓ)
      ?_ hs F l
  rw [L.arc_lower_reverse b c δ.project z hz]
  exact L.arc_zero b c δ z hz hf hW hflip

end UniqueCFT.Report.Radial.CubeChart
end
