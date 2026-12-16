module

public import UniqueCFT.Lattice.Report.Arc.CenterPoint
public import UniqueCFT.Lattice.Report.Arc.TaylorTangent

/-! The lifted slice Jacobian and the derivative of the drift over
an arbitrary finite coefficient algebra. The identity holds before
imposing the reduced equations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Report.Null Report.Arc Filter TensorProduct
open scoped TensorProduct Topology

private theorem analytic_direction {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {x : X} (hf : AnalyticAt ℝ f x) (h : X) :
    AnalyticAt ℝ (fun u => fderiv ℝ f u h) x :=
  ((ContinuousLinearMap.apply ℝ Y h).analyticAt _).comp hf.fderiv

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {T : E → E} {x : E}
    (M : Germ T x) (b : Report.Null.Base A) (z : A ⊗[ℝ] M.Base)

def arcJacobian : A ⊗[ℝ] M.Base →ₗ[A] A ⊗[ℝ] E :=
  taylorTangent b z M.lift

theorem arc_jacobian_residue (hz : coefficient b.residue.toLinearMap z = 0) (hT : AnalyticAt ℝ T x)
    (y : A ⊗[ℝ] M.Base) :
    coefficient b.residue.toLinearMap (M.arcJacobian b z y) =
      M.Base.subtype (coefficient b.residue.toLinearMap y) := by
  have hl : AnalyticAt ℝ M.lift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ M.analytic_lift hT
  rw [arcJacobian,taylorTangent_residue b z hl,hz,M.lift_derivative.hasFDerivAt.fderiv]
  rfl

theorem arc_jacobian_one (hz : coefficient b.residue.toLinearMap z = 0) (hT : AnalyticAt ℝ T x)
    (y : M.Base) :
    taylorMap b (M.arcPoint b z) T (M.arcJacobian b z (1 ⊗ₜ[ℝ] y)) -
      M.arcJacobian b z (1 ⊗ₜ[ℝ] y) =
      M.Base.subtype.baseChange A (taylorMap b z M.drift (1 ⊗ₜ[ℝ] y)) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have : CompleteSpace M.Base := FiniteDimensional.completeSpace ℝ _
  have hl : AnalyticAt ℝ M.lift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ M.analytic_lift hT
  have hd : AnalyticAt ℝ M.drift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ M.analytic_drift hT
  have ht : AnalyticAt ℝ (fderiv ℝ T) (M.lift (coefficient b.residue.toLinearMap z)) := by
    rw [hz,M.lift_zero]
    exact hT.fderiv
  have hv : AnalyticAt ℝ (fun u => fderiv ℝ M.lift u y) (coefficient b.residue.toLinearMap z) :=
    analytic_direction hl y
  have hw : AnalyticAt ℝ (fun u => fderiv ℝ M.drift u y) (coefficient b.residue.toLinearMap z) :=
    analytic_direction hd y
  have he : (fun u => (fderiv ℝ T ∘ M.lift) u (fderiv ℝ M.lift u y) - fderiv ℝ M.lift u y)
      =ᶠ[𝓝 (coefficient b.residue.toLinearMap z)]
      M.Base.subtypeL ∘ (fun u => fderiv ℝ M.drift u y) := by
    rw [hz]
    exact (M.jacobian hT).mono fun _ h => h y
  rw [arcJacobian,taylorTangent_one b z hl,arcPoint,taylorMap_eq,
    ← taylorValue_comp b z hl ht,← taylorValue_apply b z (ht.comp hl) hv,
    ← taylorValue_sub b z (Jet.analytic_apply (ht.comp hl) hv) hv,
    taylorValue_congr b z he,taylorValue_linear b z hw,
    ← taylorTangent_end,taylorTangent_one b z hd]
  rfl

theorem arc_jacobian (hz : coefficient b.residue.toLinearMap z = 0) (hT : AnalyticAt ℝ T x)
    (y : A ⊗[ℝ] M.Base) :
    taylorMap b (M.arcPoint b z) T (M.arcJacobian b z y) - M.arcJacobian b z y =
      M.Base.subtype.baseChange A (taylorMap b z M.drift y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a v =>
    rw [tmul_eq_smul_one_tmul,map_smul,map_smul,map_smul,map_smul]
    have hh := congrArg (fun w => a • w) (M.arc_jacobian_one b z hz hT v)
    simpa only [smul_sub] using hh
  | add u v hu hv =>
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm,hu,hv]

end UniqueCFT.Rigidity.Germ
end
