module

public import UniqueCFT.Lattice.Report.Arc.CenterJacobian
public import UniqueCFT.Lattice.Report.Arc.TaylorNatural

/-! Compatibility of the lifted point, its Jacobian, and the reduced
equations with a change of finite algebra. The derivative of a lifted
point is the lifted derivative of its center parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct
open scoped TensorProduct

variable {E F A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B) (q : A ⊗[ℝ] E)

theorem taylorTangent_project {f : E → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) (y : A ⊗[ℝ] E) :
    π.toLinearMap.rTensor F (taylorTangent b q f y) =
      taylorTangent c (π.toLinearMap.rTensor E q) f (π.toLinearMap.rTensor E y) := by
  let D : Differential A B := ⟨π,0,by simp⟩
  exact (D.lower_apply (taylorTangent b q f) y).trans
    (LinearMap.congr_fun (taylorTangent_lower b c q D hf) _)

end UniqueCFT.Report.Arc
namespace UniqueCFT.Rigidity.Germ

open Report.Null Report.Arc TensorProduct
open scoped TensorProduct

variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {T : E → E} {x : E} (M : Germ T x)
    (b : Report.Null.Base A) (c : Report.Null.Base B) (π : A →ₐ[ℝ] B)
    (D : Differential A B) (z : A ⊗[ℝ] M.Base)

theorem arc_project (hz : coefficient b.residue.toLinearMap z = 0) (hT : AnalyticAt ℝ T x) :
    π.toLinearMap.rTensor E (M.arcPoint b z) =
      M.arcPoint c (π.toLinearMap.rTensor M.Base z) :=
  taylorValue_project b c π z (hz.symm ▸ M.analytic_lift hT)

theorem arc_dot (hz : coefficient b.residue.toLinearMap z = 0) (hT : AnalyticAt ℝ T x) :
    D.dot.rTensor E (M.arcPoint b z) =
      M.arcJacobian c (D.project.toLinearMap.rTensor M.Base z) (D.dot.rTensor M.Base z) :=
  taylorValue_dot b c D z (hz.symm ▸ M.analytic_lift hT)

theorem arc_jacobian_project (hz : coefficient b.residue.toLinearMap z = 0)
    (hT : AnalyticAt ℝ T x) (y : A ⊗[ℝ] M.Base) :
    π.toLinearMap.rTensor E (M.arcJacobian b z y) =
      M.arcJacobian c (π.toLinearMap.rTensor M.Base z) (π.toLinearMap.rTensor M.Base y) :=
  taylorTangent_project b c π z (hz.symm ▸ M.analytic_lift hT) y

theorem arc_drift_project (hz : coefficient b.residue.toLinearMap z = 0)
    (hT : AnalyticAt ℝ T x) (hzero : taylorValue b z M.drift = 0) :
    taylorValue c (π.toLinearMap.rTensor M.Base z) M.drift = 0 := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have : CompleteSpace M.Base := FiniteDimensional.completeSpace ℝ _
  have hd : AnalyticAt ℝ M.drift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ M.analytic_drift hT
  rw [← taylorValue_project b c π z hd,hzero,map_zero]

end UniqueCFT.Rigidity.Germ
end
