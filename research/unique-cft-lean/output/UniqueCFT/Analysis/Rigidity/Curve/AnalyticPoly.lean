module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Sign.Basic

/-! Polynomial families in one variable with a fixed degree bound
and analytic coefficient functions on a real parameter space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure AnalyticPoly (p : E → ℝ[X]) : Prop where
  analytic : ∀ n, AnalyticAt ℝ (fun y => (p y).coeff n) 0
  bound : ∃ d : ℕ, ∀ y, (p y).natDegree ≤ d

namespace AnalyticPoly

variable {p q : E → ℝ[X]}

theorem one : AnalyticPoly (fun _ : E => (1 : ℝ[X])) :=
  ⟨fun _ => analyticAt_const,0,fun _ => natDegree_one.le⟩

theorem mul (hp : AnalyticPoly p) (hq : AnalyticPoly q) :
    AnalyticPoly (fun y => p y * q y) := by
  constructor
  · intro n
    simp only [Polynomial.coeff_mul]
    exact Finset.analyticAt_fun_sum _ fun i _ => (hp.analytic i.1).mul (hq.analytic i.2)
  obtain ⟨a,ha⟩ := hp.bound
  obtain ⟨b,hb⟩ := hq.bound
  exact ⟨a+b,fun y => natDegree_mul_le.trans (add_le_add (ha y) (hb y))⟩

theorem derivative (hp : AnalyticPoly p) :
    AnalyticPoly (fun y => Polynomial.derivative (p y)) := by
  constructor
  · intro n
    simp only [Polynomial.coeff_derivative]
    exact (hp.analytic (n+1)).mul analyticAt_const
  obtain ⟨a,ha⟩ := hp.bound
  exact ⟨a,fun y => (natDegree_derivative_le _).trans (Nat.sub_le _ _ |>.trans (ha y))⟩

theorem prod {ι : Type*} {q : ι → E → ℝ[X]} (s : Finset ι)
    (hq : ∀ i ∈ s, AnalyticPoly (q i)) :
    AnalyticPoly (fun y => ∏ i ∈ s, q i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (E := E))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hq i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hq j (Finset.mem_insert_of_mem hj))

end AnalyticPoly
end UniqueCFT.Rigidity.Curve
end
