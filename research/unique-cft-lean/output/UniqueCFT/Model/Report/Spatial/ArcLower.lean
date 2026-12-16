module

public import UniqueCFT.Model.Report.Spatial.ArcTransport
public import UniqueCFT.Model.Report.Spatial.ArcStationary
public import UniqueCFT.Lattice.Report.Arc.MeanProject

/-! A stationary law on the projected arc is a law for the projected
likelihoods. Its mean agrees with the higher mean under any algebra
map, including those that are not onto. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    (hu : L.state.PosteriorUnique)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B)
    (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    {Λ : Local A P.menu.A →ₗ[A] A} {ℓ : Local B P.menu.A →ₗ[B] B}

include hz

theorem arc_lower_reverse :
    Posterior.reverse w a (π.toLinearMap.rTensor _ (L.arcInput b z))
      ((L.arcReading b z).project c π) = L.arcReverse c (π.toLinearMap.rTensor _ z) := by
  rw [L.arcInput_project b c π z hz,L.arcReading_project b c π z hz]
  rfl

theorem lower_law (hℓ : L.ArcLaw c (π.toLinearMap.rTensor _ z) ℓ) :
    StationaryLaw c w a (π.toLinearMap.rTensor _ (L.arcInput b z))
      (Posterior.reverse w a (π.toLinearMap.rTensor _ (L.arcInput b z))
        ((L.arcReading b z).project c π)) P.menu.flip (L.action.act Cube.negative) ℓ := by
  rw [L.arc_lower_reverse b c π z hz,L.arcInput_project b c π z hz]
  exact hℓ

include hu in
theorem arc_mean_project (hΛ : L.ArcLaw b z Λ)
    (hℓ : L.ArcLaw c (π.toLinearMap.rTensor _ z) ℓ) (F : Local A P.menu.A) :
    π (Λ F) = ℓ (π.toLinearMap.rTensor _ F) :=
  (L.arc_solved b z hz).project_mean π hΛ (L.lower_law b c π z hz hℓ)
    (L.arc_unique hu b z hz) F

end UniqueCFT.Report.Radial.CubeChart
end
