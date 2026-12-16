module

public import UniqueCFT.Analysis.Rigidity.ParametricOrder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! The successive analytic quotients give the Taylor coefficients
in the last variable. Relating them to repeated partial derivatives
allows the centering equation to be solved analytically. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Hadamard

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {a : E} {x : E × ℝ}

theorem vertical (hf : AnalyticAt ℝ f x) :
    HasDerivAt (fun t => f (x.1,t)) (normal f x) x.2 := by
  have ht : HasDerivAt (fun t : ℝ => (x.1,t)) ((0:E),1) x.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (x.1,t)) x.2 ht

def jet (f : E × ℝ → ℝ) : ℕ → E × ℝ → ℝ
  | 0 => f
  | k+1 => normal (jet f k)

theorem analytic_jet (hf : AnalyticAt ℝ f x) (n : ℕ) : AnalyticAt ℝ (jet f n) x := by
  induction n with
  | zero => exact hf
  | succ n ih => exact analytic_normal ih

theorem jet_quotient (hf : AnalyticAt ℝ f (a,0)) (n : ℕ) :
    ∀ᶠ x in 𝓝 (a,(0:ℝ)), jet f (n+1) x =
      ((n+1:ℕ):ℝ) * jet (quotient f) n x + x.2*jet (quotient f) (n+1) x := by
  have hv (x : E × ℝ) : Tendsto (fun t : ℝ => (x.1,t)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  induction n with
  | zero =>
    filter_upwards [hf.eventually_analyticAt,(analytic_quotient hf).eventually_analyticAt,
      eventually_eventually_nhds.mpr (expand hf)] with x hx hq he
    have he' : (fun t => f (x.1,t)) =ᶠ[𝓝 x.2]
        (fun t => f (x.1,0) + t*quotient f (x.1,t)) := (hv x).eventually he
    have h := (((hasDerivAt_id' x.2).mul (vertical hq)).const_add
      (f (x.1,0))).congr_of_eventuallyEq he'
    simpa only [jet,Nat.zero_add,Nat.cast_one,one_mul,Prod.mk.eta] using (vertical hx).unique h
  | succ n ih =>
    filter_upwards [hf.eventually_analyticAt,(analytic_quotient hf).eventually_analyticAt,
      eventually_eventually_nhds.mpr ih] with x hx hq he
    have he' : (fun t => jet f (n+1) (x.1,t)) =ᶠ[𝓝 x.2]
        (fun t => ((n+1:ℕ):ℝ)*jet (quotient f) n (x.1,t) +
          t*jet (quotient f) (n+1) (x.1,t)) := (hv x).eventually he
    have h := (((vertical (analytic_jet hq n)).const_mul ((n+1:ℕ):ℝ)).add
      ((hasDerivAt_id' x.2).mul (vertical (analytic_jet hq (n+1))))).congr_of_eventuallyEq he'
    have hd := (vertical (analytic_jet hx (n+1))).unique h
    simp only [jet,Prod.mk.eta,Nat.cast_add,Nat.cast_one] at hd ⊢
    rw [hd]
    ring

theorem jet_eq_factorial (hf : AnalyticAt ℝ f (a,0)) (n : ℕ) :
    jet f n (a,0) = (n.factorial:ℝ)*coeff f n a := by
  induction n generalizing f with
  | zero => simp [jet,coeff,tail]
  | succ n ih =>
    rw [(jet_quotient hf n).self_of_nhds,zero_mul,add_zero,
      ih (analytic_quotient hf),Nat.factorial_succ,Nat.cast_mul,mul_assoc]
    have ht (k : ℕ) : tail (quotient f) k = tail f (k+1) := by
      induction k with
      | zero => rfl
      | succ k hk => exact congrArg quotient hk
    rw [coeff,coeff,ht]

end UniqueCFT.Rigidity.Hadamard
end
