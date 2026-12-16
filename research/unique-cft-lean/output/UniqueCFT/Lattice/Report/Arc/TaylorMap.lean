module

public import UniqueCFT.Lattice.Report.Arc.TaylorTerm
public import UniqueCFT.Lattice.Report.Arc.Jet
import Mathlib.Tactic.Ring

/-! Finite scalar extension of the derivative of an analytic germ.
The same coefficient algebra acts on both source and target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct
open scoped TensorProduct Classical

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Base A) (q : A ⊗[ℝ] E) (f : E → E)

def taylorMap : Module.End A (A ⊗[ℝ] E) :=
  ∑ n ∈ Finset.range b.order, ∑ r : Fin n → Slots A,
    ((n.factorial:ℝ)⁻¹ • ∏ k, infinitesimal b (r k)) •
      (iteratedFDeriv ℝ n (fderiv ℝ f) (coefficient b.residue.toLinearMap q)
        (fun k => directions q (r k))).toLinearMap.baseChange A

variable [CompleteSpace E]

theorem taylorMap_read (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (l : A →ₗ[ℝ] ℝ) (L : E →L[ℝ] ℝ) (h : E) :
    L (coefficient l (taylorMap b q f (1 ⊗ₜ[ℝ] h))) =
      l (taylor b q (fun u => L (fderiv ℝ f u h))) := by
  rw [Jet.expansion]
  simp only [taylorMap,Jet.coeff,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.baseChange_tmul,
    smul_tmul',smul_eq_mul,mul_one,map_sum,coefficient_tmul,map_smul,
    ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => ?_
  rw [jet_derivative hf,iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  ring

end UniqueCFT.Report.Arc
end
