module

public import UniqueCFT.Lattice.Report.Arc.JetOperator

/-! The projection and derivative distinguish two coefficients
even after a linear correction through the projection. The same
argument applies to a vector-valued slot of a Ward kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Differential

open UniqueCFT.Rigidity.Arc
open scoped Classical TensorProduct

theorem separated {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p d : E →L[ℝ] F}
    (h : ∀ x, p x = 0 → d x = 0 → x = 0) (x y : E)
    (hp : p x = p y) (hd : d x = d y) : x = y :=
  sub_eq_zero.mp (h (x-y) ((map_sub p x y).trans (sub_eq_zero.mpr hp))
    ((map_sub d x y).trans (sub_eq_zero.mpr hd)))

theorem corrected {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p d : E →L[ℝ] F}
    (h : ∀ x y, p x = p y → d x = d y → x = y) (Γ : F →L[ℝ] F)
    (x y : E) (hp : p x = p y) (hd : (d + Γ.comp p) x = (d + Γ.comp p) y) :
    x = y := by
  simp only [add_apply,ContinuousLinearMap.comp_apply,hp] at hd
  exact h x y hp (add_right_cancel hd)

variable {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] (D : Differential A B)
    (hs : ∀ x, D.project x = 0 → D.dot x = 0 → x = 0)

include hs in
theorem separateEqual :
    let _ := inducedGroup A
    let _ := inducedSpace A
    let _ := inducedGroup B
    let _ := inducedSpace B
    ∀ x y : A, D.projectOp x = D.projectOp y → D.dotOp x = D.dotOp y → x = y := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedGroup B
  let _ := inducedSpace B
  exact separated (p := D.projectOp) (d := D.dotOp) (D.separateOp hs)

variable (H : Type) [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

include hs in
theorem separateTensorEqual :
    let _ := inducedGroup (A ⊗[ℝ] H)
    let _ := inducedSpace (A ⊗[ℝ] H)
    let _ := inducedGroup (B ⊗[ℝ] H)
    let _ := inducedSpace (B ⊗[ℝ] H)
    ∀ x y : A ⊗[ℝ] H, D.projectTensor H x = D.projectTensor H y →
      D.dotTensor H x = D.dotTensor H y → x = y := by
  let _ := inducedGroup (A ⊗[ℝ] H)
  let _ := inducedSpace (A ⊗[ℝ] H)
  let _ := inducedGroup (B ⊗[ℝ] H)
  let _ := inducedSpace (B ⊗[ℝ] H)
  exact separated (p := D.projectTensor H) (d := D.dotTensor H) (D.separateTensor H hs)

include hs in
theorem separateCorrected :
    let _ := inducedGroup (A ⊗[ℝ] H)
    let _ := inducedSpace (A ⊗[ℝ] H)
    let _ := inducedGroup (B ⊗[ℝ] H)
    let _ := inducedSpace (B ⊗[ℝ] H)
    ∀ Γ : (B ⊗[ℝ] H) →L[ℝ] B ⊗[ℝ] H, ∀ x y : A ⊗[ℝ] H,
      D.projectTensor H x = D.projectTensor H y →
      (D.dotTensor H + Γ.comp (D.projectTensor H)) x =
        (D.dotTensor H + Γ.comp (D.projectTensor H)) y → x = y := by
  let _ := inducedGroup (A ⊗[ℝ] H)
  let _ := inducedSpace (A ⊗[ℝ] H)
  let _ := inducedGroup (B ⊗[ℝ] H)
  let _ := inducedSpace (B ⊗[ℝ] H)
  exact corrected (p := D.projectTensor H) (d := D.dotTensor H) (D.separateTensorEqual hs H)

end UniqueCFT.Report.Arc.Differential
end
