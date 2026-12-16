module

public import UniqueCFT.Lattice.Report.Arc.TaylorTerm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp

/-! Appending one basis slot converts a Taylor coefficient into a
sum of one-step directional derivatives. The last slot is removed
before applying the product rule, so no symmetry theorem is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Jet

open Null Filter
open scoped TensorProduct Classical Topology

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Base A) (q : A ⊗[ℝ] E)
    {f g : E → ℝ}

def diff (i : Slots A) (f : E → ℝ) (x : E) := fderiv ℝ f x (directions q i)

theorem analytic_diff (i : Slots A) {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (diff q i f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (directions q i)).analyticAt _).comp hf.fderiv

theorem diff_mul (i : Slots A) {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    diff q i (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => diff q i f y * g y + f y * diff q i g y := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y hy hz
  simp only [diff,fderiv_fun_mul hy.differentiableAt hz.differentiableAt,
    add_apply,smul_apply,smul_eq_mul]
  rw [add_comm,mul_comm (g y)]

theorem derivative {x : E} (hf : AnalyticAt ℝ f x) (n : ℕ) (i : Slots A)
    (r : Fin n → Slots A) :
    iteratedFDeriv ℝ (n+1) f x
      (fun k => directions q (Fin.snoc (α := fun _ => Slots A) r i k)) =
    iteratedFDeriv ℝ n (diff q i f) x (fun k => directions q (r k)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (directions q i)
  rw [iteratedFDeriv_succ_apply_right,Fin.snoc_last]
  have he : diff q i f = L ∘ fderiv ℝ f := rfl
  have hc : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv.contDiffAt
  rw [he,L.iteratedFDeriv_comp_left hc le_rfl]
  have hu : Fin.init (α := fun _ => E) (fun k => directions q (Fin.snoc (α := fun _ => Slots A) r i k)) =
      fun k => directions q (r k) := by
    funext k
    rw [Fin.init,Fin.snoc_castSucc]
  rw [hu]
  rfl

theorem step (n : ℕ) (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q)) :
    ((n:ℝ)+1) • coeff B q f (n+1) =
      ∑ i, infinitesimal B i * coeff B q (diff q i f) n := by
  let e := Fin.snocEquiv (n := n) (fun _ => Slots A)
  rw [coeff,← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff,Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [e,Fin.snocEquiv_apply,derivative q hf,Fin.prod_univ_castSucc,
    Fin.snoc_castSucc,Fin.snoc_last,smul_smul,mul_smul_comm]
  rw [mul_comm (infinitesimal B i)]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

end UniqueCFT.Report.Arc.Jet
end
