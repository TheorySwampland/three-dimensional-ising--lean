module

public import UniqueCFT.Analysis.Quadrature.Period
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! A bound for the oscillation of a periodic vector-valued curve
from a single pure derivative of any positive order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M T : ℝ} {p : ℕ}

theorem periodic_chain (F : ℕ → ℝ → E) (hp : Periodic (F 0) T)
    (hd : ∀ j < p, ∀ t, HasDerivAt (F j) (F (j+1) t) t) (j : ℕ) (hj : j ≤ p) :
    Periodic (F j) T := by
  induction j with
  | zero => exact hp
  | succ j ih => exact period_derivative (ih (Nat.le_of_succ_le hj)) (hd j hj)

theorem chain_oscillation (F : ℕ → ℝ → E) (hp : Periodic (F 0) T)
    (ht : 0 < T) (hn : 1 ≤ p)
    (hd : ∀ j < p, ∀ t, HasDerivAt (F j) (F (j+1) t) t)
    (hb : ∀ t, ‖F p t‖ ≤ M) (x y : ℝ) :
    ‖F 0 x - F 0 y‖ ≤ T^p * M := by
  induction p generalizing M with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa only [Nat.zero_add,pow_one] using oscillation hp ht (hd 0 (by decide)) hb x y
    | succ n =>
      have he := lower_derivative (periodic_chain F hp hd n (by omega)) ht
        (hd n (by omega)) (hd (n+1) (by omega)) hb
      exact (ih (by omega) (fun j hj => hd j (by omega)) he).trans_eq
        (by rw [pow_succ T (n+1),mul_assoc])

theorem order_oscillation {f : ℝ → E} (hp : Periodic f T)
    (ht : 0 < T) (hn : 1 ≤ p) (hf : ContDiff ℝ p f)
    (hb : ∀ t, ‖iteratedDeriv p f t‖ ≤ M) (x y : ℝ) :
    ‖f x - f y‖ ≤ T^p * M := by
  have hd (j : ℕ) (hj : j < p) (t : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f t) t := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast hj) t).hasDerivAt
  have h₀ : Periodic (iteratedDeriv 0 f) T := by rw [iteratedDeriv_zero]; exact hp
  simpa only [iteratedDeriv_zero] using
    chain_oscillation (fun j => iteratedDeriv j f) h₀ ht hn hd hb x y

end UniqueCFT.Rigidity.Quadrature
end
