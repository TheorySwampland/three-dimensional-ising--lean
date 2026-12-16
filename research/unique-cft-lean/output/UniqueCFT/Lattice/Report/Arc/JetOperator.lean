module

public import UniqueCFT.Analysis.Rigidity.Arc.Banach
public import UniqueCFT.Lattice.Report.Arc.JetDifferential

/-! Jointly separating projection and derivative maps in finite
coordinate norms, on coefficients and on vector-valued jets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open scoped TensorProduct Classical

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

abbrev inducedOperator (p : E →ₗ[ℝ] F) :
    let _ := inducedGroup E
    let _ := inducedSpace E
    let _ := inducedGroup F
    let _ := inducedSpace F
    E →L[ℝ] F := by
  let _ := inducedGroup E
  let _ := inducedSpace E
  let _ := inducedGroup F
  let _ := inducedSpace F
  exact LinearMap.toContinuousLinearMap p

theorem induced_separate {p d : E →ₗ[ℝ] F} (hs : ∀ x, p x = 0 → d x = 0 → x = 0) :
    let _ := inducedGroup E
    let _ := inducedSpace E
    let _ := inducedGroup F
    let _ := inducedSpace F
    ∀ x : E, inducedOperator p x = 0 → inducedOperator d x = 0 → x = 0 :=
  hs

end

end UniqueCFT.Rigidity.Arc

namespace UniqueCFT.Report.Arc.Differential

open UniqueCFT.Rigidity.Arc
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] (D : Differential A B)

abbrev projectOp := inducedOperator (E := A) (F := B) D.project.toLinearMap

abbrev dotOp := inducedOperator (E := A) (F := B) D.dot

theorem separateOp (hs : ∀ x, D.project x = 0 → D.dot x = 0 → x = 0) :
    let _ := inducedGroup A
    let _ := inducedSpace A
    let _ := inducedGroup B
    let _ := inducedSpace B
    ∀ x : A, D.projectOp x = 0 → D.dotOp x = 0 → x = 0 := hs

variable (H : Type) [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

abbrev projectTensor :=
  inducedOperator (E := A ⊗[ℝ] H) (F := B ⊗[ℝ] H) (D.project.toLinearMap.rTensor H)

abbrev dotTensor :=
  inducedOperator (E := A ⊗[ℝ] H) (F := B ⊗[ℝ] H) (D.dot.rTensor H)

theorem separateTensor (hs : ∀ x, D.project x = 0 → D.dot x = 0 → x = 0) :
    let _ := inducedGroup (A ⊗[ℝ] H)
    let _ := inducedSpace (A ⊗[ℝ] H)
    let _ := inducedGroup (B ⊗[ℝ] H)
    let _ := inducedSpace (B ⊗[ℝ] H)
    ∀ x : A ⊗[ℝ] H, D.projectTensor H x = 0 → D.dotTensor H x = 0 → x = 0 :=
  fun _ hp hd => tensor_separate (E := A) (F := B) (G := B)
    (p := D.project.toLinearMap) (d := D.dot) hs hp hd

end UniqueCFT.Report.Arc.Differential
end
