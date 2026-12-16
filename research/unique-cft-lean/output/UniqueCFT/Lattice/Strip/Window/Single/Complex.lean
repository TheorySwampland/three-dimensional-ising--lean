module

public import UniqueCFT.Lattice.Strip.Window.Single.Update
public import UniqueCFT.Lattice.Strip.Window.Interior.PlaneForm
public import UniqueCFT.Lattice.PlaneReferencePatch

/-! Complexifying the real plane action gives the update of the actual
reference law, including its projection onto the unbounded exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open Interior (inclusion inclusion_ae)
open Coupling (globalGerm localGerm localGerm_le localGerm_le_globalGerm)
open UniqueCFT.Transfer (germSpace)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (u : Planar.Patch)

/-- Restricting the ambient real projection to the global germ. -/
theorem region_projection (U : Set ℂ) (x : Plane μ) :
    (germSpace μ U).starProjection x.val = ((region μ U).starProjection x).val := by
  have hle : germSpace μ U ≤ germSpace μ Set.univ :=
    lpMeas_mono _ (localGerm_le_globalGerm U)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ((region μ U).orthogonalProjectionOnto x).property
  · intro y hy
    exact (region μ U).starProjection_inner_eq_zero x (⟨y, hle hy⟩ : Plane μ) hy

theorem projection_complex (U : Set ℂ) (x : Plane μ) :
    Planar.projection μ.toMeasure (localGerm_le_globalGerm U)
      (inclusion globalGerm μ.toMeasure x) =
        inclusion globalGerm μ.toMeasure ((region μ U).starProjection x) := by
  have : Fact (localGerm U ≤ (inferInstance : MeasurableSpace TemperedField)) := ⟨localGerm_le U⟩
  apply Subtype.ext
  exact (complexVector_project (m := localGerm U) x.val).trans
    (congrArg complexVector (region_projection U x))

theorem correction_complex (x : Plane μ) :
    ((Planar.Records.ofRealization r).correction u).root.op
      (inclusion globalGerm μ.toMeasure x) =
        inclusion globalGerm μ.toMeasure (correction r u x) := by
  apply Planar.eq_of_ae
  refine (((Planar.Records.ofRealization r).correction u).root.op_ae _).trans ?_
  filter_upwards [inclusion_ae globalGerm μ.toMeasure x,
    inclusion_ae globalGerm μ.toMeasure (correction r u x), correction_ae r u x] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, Complex.ofReal_mul]
  rfl

theorem update_inclusion (x : Plane μ) :
    (Planar.Records.ofRealization r).update u (inclusion globalGerm μ.toMeasure x) =
      inclusion globalGerm μ.toMeasure (update r u x) := by
  change ((Planar.Records.ofRealization r).correction u).root.op
    (Planar.projection μ.toMeasure (localGerm_le_globalGerm u.coreᶜ)
      (((Planar.Records.ofRealization r).correction u).root.op
        (inclusion globalGerm μ.toMeasure x))) = _
  rw [correction_complex, projection_complex, correction_complex]
  rfl

theorem update_complex (x : Plane μ) :
    ((Planar.Records.ofRealization r).update u (inclusion globalGerm μ.toMeasure x)).val =
      complexVector (update r u x).val :=
  congrArg Subtype.val (update_inclusion r u x)


end Single

end UniqueCFT.StripWindow
end
