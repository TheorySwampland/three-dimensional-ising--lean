module

public import UniqueCFT.Lattice.Report.Arc.CenterLaw
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The actual cell law includes the one-site ratio at the origin.
Its size-zero box has no site other than the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Instrument Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q u : A ⊗[ℝ] Space Y} {T : Reading B n Y}

theorem CellLaw.center (h : CellLaw w a q u T) : CenterLaw w a q u T := by
  intro x c
  let i : ↥(box 0) := ⟨0,mem_box_iff_latticeRadius_le.mpr (latticeRadius_eq_zero.mpr rfl).le⟩
  let v : ↥(box 0) → Y := fun _ => x 0
  have hz (j : ↥(box 0)) : j.val = 0 :=
    latticeRadius_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_box_iff_latticeRadius_le.mp j.property))
  have ht : Function.update v i c = fun _ => c := by
    funext j
    rw [show j = i from Subtype.ext (hz j),Function.update_self]
  have he : overwrite (box 0) x v = x := by
    funext j
    by_cases hj : j ∈ box 0
    · rw [overwrite,dite_eq_left hj]
      exact congrArg x (hz ⟨j,hj⟩).symm
    rw [overwrite,dite_eq_right hj]
  have hh := h 0 x v i c
  rw [ht,he] at hh
  exact hh

end UniqueCFT.Report.Arc.Posterior
end
