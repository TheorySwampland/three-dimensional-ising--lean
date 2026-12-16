module

public import UniqueCFT.Analysis.Rigidity.Arc.Series
public import UniqueCFT.Analysis.Rigidity.Approx.TaylorEval
public import UniqueCFT.Analysis.Rigidity.Approx.Realize

/-! The convergent series ring realizes both the residual and the
Jacobian in the same real basis. Thus the matrix argument only needs
jet tests at the actual residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Module Filter MvPowerSeries Approx
open scoped Topology

variable {ι : Type} [Fintype ι]

theorem smooth_realization (r : convergent ι) :
    ∃ v : (ι → ℝ) → ℂ, realize ι r = ↑v ∧ ContDiffAt ℝ 1 v 0 ∧
      v 0 = constantCoeff ((convergent ι).val.toRingHom r) :=
  ⟨Approx.eval r.val,realize_eq _,(Conv.analytic r.property).contDiffAt,eval_zero _⟩

variable [DecidableEq ι]

def convergentScalar {f : (ι → ℝ) → ℝ} (h : AnalyticAt ℝ f 0) : convergent ι :=
  ⟨scalar f,conv_taylor h⟩

theorem realize_scalar {f : (ι → ℝ) → ℝ} (h : AnalyticAt ℝ f 0) :
    realize ι (convergentScalar h) = ↑(fun x => (f x : ℂ)) := by
  rw [realize_eq]
  exact Filter.Germ.coe_eq.mpr (eval_taylor h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem relative_of_jets (b : Basis ι ℝ E)
    (hu : PreservesConstants (convergent ι).val.toRingHom)
    {F : E → E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (h₀ : HasFDerivAt F (0 : E →L[ℝ] E) 0)
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u) (ht : PairingTest b F B) :
    ∃ G, G 0 = B ∧ Relative G F := by
  let := FiniteDimensional.completeSpace ℝ E
  let f (i : ι) := convergentScalar (analytic_residual b hF i)
  let D (i j : ι) := convergentScalar (analytic_column b hF i j)
  exact relative_of_arcs (φ := realize ι) (f := f) (D := D)
    b hu smooth_realization hF.contDiffAt hz h₀ hp
    (fun i => realize_scalar (analytic_residual b hF i))
    (fun i j => realize_scalar (analytic_column b hF i j)) ht

end UniqueCFT.Rigidity.Arc
end
