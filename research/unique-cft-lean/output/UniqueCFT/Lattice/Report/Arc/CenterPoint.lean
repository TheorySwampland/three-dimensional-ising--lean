module

public import UniqueCFT.Lattice.Report.Arc.TaylorChain
public import UniqueCFT.Analysis.Rigidity.Jacobian

/-! A zero of the reduced equation in a finite algebra lifts to a
fixed point of the original analytic germ in the same algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Report.Null Report.Arc Filter TensorProduct
open scoped TensorProduct Topology

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {T : E → E} {x : E}
    (M : Germ T x) (b : Report.Null.Base A) (z : A ⊗[ℝ] M.Base)

def arcPoint : A ⊗[ℝ] E := taylorValue b z M.lift

theorem arc_residue (hz : coefficient b.residue.toLinearMap z = 0) :
    coefficient b.residue.toLinearMap (M.arcPoint b z) = x := by
  rw [arcPoint,taylorValue_residue,hz,M.lift_zero]

theorem arc_equation (hz : coefficient b.residue.toLinearMap z = 0) (hT : AnalyticAt ℝ T x) :
    taylorValue b (M.arcPoint b z) T - M.arcPoint b z =
      M.Base.subtype.baseChange A (taylorValue b z M.drift) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have : CompleteSpace M.Base := FiniteDimensional.completeSpace ℝ _
  have hl : AnalyticAt ℝ M.lift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ M.analytic_lift hT
  have hd : AnalyticAt ℝ M.drift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ M.analytic_drift hT
  have ht : AnalyticAt ℝ T (M.lift (coefficient b.residue.toLinearMap z)) := by
    rwa [hz,M.lift_zero]
  have he : (fun u => (T ∘ M.lift) u - M.lift u) =ᶠ[𝓝 (coefficient b.residue.toLinearMap z)]
      M.Base.subtypeL ∘ M.drift := by
    rw [hz]
    exact M.lift_identity.mono fun _ h => h.2
  rw [arcPoint,← taylorValue_comp b z hl ht,← taylorValue_sub b z (ht.comp hl) hl,
    taylorValue_congr b z he,taylorValue_linear b z hd]
  rfl

theorem arc_fixed (hz : coefficient b.residue.toLinearMap z = 0) (hT : AnalyticAt ℝ T x)
    (hzero : taylorValue b z M.drift = 0) :
    taylorValue b (M.arcPoint b z) T = M.arcPoint b z := by
  rw [← sub_eq_zero,M.arc_equation b z hz hT,hzero,map_zero]

end UniqueCFT.Rigidity.Germ
end
