module

public import UniqueCFT.Lattice.Report.Arc.TaylorProduct
public import UniqueCFT.Lattice.Report.Arc.TaylorExp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-! The first m homogeneous terms of an analytic exponential are
unchanged by replacing the scalar exponential with its order-m
truncation at the base point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Jet

open Null Filter
open scoped TensorProduct Classical Topology

theorem finiteExp_step {A : Type} [CommRing A] [Algebra ℝ A] (n : ℕ) (x : A) :
    finiteExp (n+1) x = finiteExp n x + (n.factorial:ℝ)⁻¹ • x^n :=
  Finset.sum_range_succ _ n

theorem finiteExp_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (finiteExp (n+1)) (finiteExp n x) x := by
  induction n with
  | zero =>
    rw [show (finiteExp 1 : ℝ → ℝ) = fun _ => 1 from funext fun z => by simp [finiteExp]]
    simpa [finiteExp] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have hm := ((hasDerivAt_id' x).pow (n+1)).const_mul (((n+1).factorial:ℝ)⁻¹)
    have he : (((n+1).factorial:ℝ)⁻¹) * (((n+1:ℕ):ℝ) * x^(n+1-1)*1) =
        (n.factorial:ℝ)⁻¹ * x^n := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      field_simp
    rw [show (finiteExp (n+1+1) : ℝ → ℝ) = fun z => finiteExp (n+1) z +
        (((n+1).factorial:ℝ)⁻¹) * z^(n+1) from funext (finiteExp_step (n+1)),
      finiteExp_step,smul_eq_mul,←he]
    exact ih.add hm

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Base A) (q : A ⊗[ℝ] E)
    {f : E → ℝ} {x : E}

theorem analytic_finiteExp (hf : AnalyticAt ℝ f x) (m : ℕ) :
    AnalyticAt ℝ (fun y => finiteExp m (f y)) x := by
  change AnalyticAt ℝ (fun y => ∑ k ∈ Finset.range m, (k.factorial:ℝ)⁻¹ * f y ^ k) x
  exact Finset.analyticAt_fun_sum _ (f := fun k y => (k.factorial:ℝ)⁻¹ * f y ^ k)
    (fun k _ => analyticAt_const.mul (hf.pow k))

theorem diff_finiteExp (hf : AnalyticAt ℝ f x) (i : Slots A) (m : ℕ) :
    diff q i (fun y => finiteExp (m+1) (f y)) =ᶠ[𝓝 x]
      fun y => finiteExp m (f y) * diff q i f y := by
  filter_upwards [hf.eventually_analyticAt] with y hy
  have hd := (finiteExp_deriv m (f y)).comp_hasFDerivAt y hy.differentiableAt.hasFDerivAt
  change diff q i (finiteExp (m+1) ∘ f) y = _
  rw [diff,hd.fderiv,smul_apply,smul_eq_mul]
  rfl

theorem exp_truncate (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hz : f (coefficient B.residue.toLinearMap q) = 0) (m n : ℕ) (hn : n < m) :
    coeff B q (fun y => Real.exp (f y)) n =
      coeff B q (fun y => finiteExp m (f y)) n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero =>
      rw [zero,zero,hz,Real.exp_zero]
      simp [finiteExp,Finset.sum_range_succ']
    | succ n =>
      apply smul_right_injective A (show (n:ℝ)+1 ≠ 0 by positivity)
      dsimp only
      rw [step B q n hf.rexp',step B q n (analytic_finiteExp hf _)]
      refine Finset.sum_congr rfl fun i _ => congrArg (infinitesimal B i * ·) ?_
      have he : diff q i (fun y => Real.exp (f y)) =ᶠ[𝓝 (coefficient B.residue.toLinearMap q)]
          fun y => Real.exp (f y) * diff q i f y := by
        filter_upwards [hf.eventually_analyticAt] with y hy
        rw [diff,fderiv_exp hy.differentiableAt,smul_apply,smul_eq_mul]
        rfl
      rw [congr B q n he,congr B q n (diff_finiteExp q hf i m),
        product B q n hf.rexp' (analytic_diff q i hf),
        product B q n (analytic_finiteExp hf _) (analytic_diff q i hf)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ih k (by simp only [Finset.mem_range] at hk; omega)]

end UniqueCFT.Report.Arc.Jet
end
