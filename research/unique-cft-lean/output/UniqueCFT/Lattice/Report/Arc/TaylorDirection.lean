module

public import UniqueCFT.Lattice.Report.Arc.TaylorValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp

/-! The directional recurrence for vector-valued coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Jet

open Null Filter
open scoped TensorProduct Classical Topology

variable {A E F : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (B : Base A) (q : A ⊗[ℝ] E)
    {f : E → F}

def vdiff (i : Slots A) (f : E → F) (x : E) := fderiv ℝ f x (directions q i)

theorem analytic_vdiff (i : Slots A) {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (vdiff q i f) x :=
  ((ContinuousLinearMap.apply ℝ F (directions q i)).analyticAt _).comp hf.fderiv

theorem vderivative {x : E} (hf : AnalyticAt ℝ f x) (n : ℕ) (i : Slots A)
    (r : Fin n → Slots A) :
    iteratedFDeriv ℝ (n+1) f x
      (fun k => directions q (Fin.snoc (α := fun _ => Slots A) r i k)) =
    iteratedFDeriv ℝ n (vdiff q i f) x (fun k => directions q (r k)) := by
  let L := ContinuousLinearMap.apply ℝ F (directions q i)
  rw [iteratedFDeriv_succ_apply_right,Fin.snoc_last]
  have he : vdiff q i f = L ∘ fderiv ℝ f := rfl
  have hc : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv.contDiffAt
  rw [he,L.iteratedFDeriv_comp_left hc le_rfl]
  have hu : Fin.init (α := fun _ => E) (fun k => directions q (Fin.snoc (α := fun _ => Slots A) r i k)) =
      fun k => directions q (r k) := by
    funext k
    rw [Fin.init,Fin.snoc_castSucc]
  rw [hu]
  rfl

theorem vstep (n : ℕ) (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q)) :
    ((n:ℝ)+1) • vector B q f (n+1) =
      ∑ i, infinitesimal B i • vector B q (vdiff q i f) n := by
  let e := Fin.snocEquiv (n := n) (fun _ => Slots A)
  rw [vector,← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vector,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [e,Fin.snocEquiv_apply,vderivative q hf,Fin.prod_univ_castSucc,
    Fin.snoc_castSucc,Fin.snoc_last,TensorProduct.smul_tmul',smul_smul,
    smul_eq_mul,mul_smul_comm]
  rw [mul_comm (infinitesimal B i)]
  congr 2
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

end UniqueCFT.Report.Arc.Jet
end
