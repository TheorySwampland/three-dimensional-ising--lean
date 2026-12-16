module

public import UniqueCFT.Model.Report.Spatial.ArcSymmetry
public import UniqueCFT.Model.Report.Spatial.ArcTransport
public import UniqueCFT.Lattice.Report.Arc.WordProject

/-! Lowering a physical arc preserves the scalar symmetry of the
posterior. In particular the actual logarithmic gain insertion is
centered, spin even and invariant under spatial inversion. -/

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

include hz in
theorem lower_symmetricRows (π : A →ₐ[ℝ] B)
    (h : L.ArcLaw c (π.toLinearMap.rTensor _ z) ℓ) :
    SymmetricRows (Posterior.reverse w a (π.toLinearMap.rTensor _ (L.arcInput b z))
      ((L.arcReading b z).project c π)) ℓ P.menu.flip (L.action.act Cube.negative) := by
  rw [L.arcInput_project b c π z hz,L.arcReading_project b c π z hz]
  exact L.arc_symmetricRows c _ (L.projected_origin b c π z hz) h

def arcInsertion :=
  δ.insertion c (L.arcReading b z) (L.arcReverse c (δ.project.toLinearMap.rTensor _ z))
    0 (unit B P.menu.A)

include hz hf hℓ

theorem insertion_scalar :
    let q := δ.project.toLinearMap.rTensor _ (L.arcInput b z)
    let T := (L.arcReading b z).project c δ.project
    ScalarDensity ℓ P.menu.flip (L.action.act Cube.negative)
      (δ.insertion c (L.arcReading b z) (Posterior.reverse w a q T) 0 (unit B P.menu.A)) := by
  have h := L.arc_solved b z hz
  refine δ.insertion_density c L.action L.spectral.odd (h.project c δ.project)
    ((L.arc_word b z hz hf).project h c δ.project) (L.lower_symmetricRows b c z hz δ.project hℓ) ?_
  rw [L.arcInput_project b c δ.project z hz]
  unfold ArcLaw at hℓ
  exact hℓ.resample

theorem arcInsertion_scalar :
    ScalarDensity ℓ P.menu.flip (L.action.act Cube.negative) (L.arcInsertion b c δ z) := by
  have h := L.insertion_scalar b c δ z hz hf hℓ
  dsimp only at h
  rw [L.arcInput_project b c δ.project z hz,L.arcReading_project b c δ.project z hz] at h
  exact h

end UniqueCFT.Report.Radial.CubeChart
end
