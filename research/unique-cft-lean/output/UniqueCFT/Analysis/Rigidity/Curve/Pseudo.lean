module

public import UniqueCFT.Analysis.Rigidity.Curve.AnalyticPoly
import Mathlib.Tactic.Ring

/-! Eliminate the leading coefficient without division. The
specialized remainder therefore remains analytic in the parameters
even at other points where the degree drops. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial

def pseudo (m n : ℕ) (p q : ℝ[X]) :=
  C (p.coeff m) * q - C (q.coeff n) * (p * X^(n-m))

theorem pseudo_eq (m n : ℕ) (p q : ℝ[X]) :
    pseudo m n p q = C (p.coeff m) * q + (-C (q.coeff n) * X^(n-m)) * p := by
  unfold pseudo
  ring

theorem pseudo_drop {m n : ℕ} (h : m ≤ n) {p q : ℝ[X]}
    (hp : p.natDegree = m) (hq : q.natDegree = n) :
    pseudo m n p q = 0 ∨ (pseudo m n p q).natDegree < n := by
  let r := pseudo m n p q
  have he (d : ℕ) (hd : n ≤ d) : r.coeff d = 0 := by
    unfold r pseudo
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega)]
    rcases hd.eq_or_lt with rfl|hlt
    · rw [show n - (n-m) = m by omega,mul_comm,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < d by omega),
      coeff_eq_zero_of_natDegree_lt (show p.natDegree < d - (n-m) by omega),mul_zero,mul_zero,
      sub_self]
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  exact lt_of_not_ge fun ht => (leadingCoeff_ne_zero.mpr hr)
    ((coeff_natDegree).symm.trans (he _ ht))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace AnalyticPoly

variable {p q : E → ℝ[X]}

theorem sub (hp : AnalyticPoly p) (hq : AnalyticPoly q) :
    AnalyticPoly (fun y => p y - q y) := by
  constructor
  · intro n
    simp only [Polynomial.coeff_sub]
    exact (hp.analytic n).sub (hq.analytic n)
  obtain ⟨m,hm⟩ := hp.bound
  obtain ⟨n,hn⟩ := hq.bound
  exact ⟨max m n,fun y => (natDegree_sub_le _ _).trans (max_le_max (hm y) (hn y))⟩

theorem scale (hp : AnalyticPoly p) {f : E → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticPoly (fun y => C (f y) * p y) := by
  constructor
  · intro n
    simp only [coeff_C_mul]
    exact hf.mul (hp.analytic n)
  obtain ⟨m,hm⟩ := hp.bound
  exact ⟨m,fun y => (natDegree_C_mul_le _ _).trans (hm y)⟩

theorem shift (hp : AnalyticPoly p) (k : ℕ) :
    AnalyticPoly (fun y => p y * X^k) :=
  hp.mul (q := fun _ => X^k) ⟨fun _ => analyticAt_const,k,fun _ => (natDegree_X_pow k).le⟩

theorem reduce (hp : AnalyticPoly p) (hq : AnalyticPoly q) (m n : ℕ) :
    AnalyticPoly (fun y => pseudo m n (p y) (q y)) :=
  (hq.scale (hp.analytic m)).sub ((hp.shift (n-m)).scale (hq.analytic n))

end AnalyticPoly

end UniqueCFT.Rigidity.Curve
end
