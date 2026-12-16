module

public import UniqueCFT.Analysis.Quadrature.Period
public import UniqueCFT.Analysis.Quadrature.Average
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! On the evenly spaced grid each shifted average has period 1/N.
Taking four derivatives commutes with the sum of translations.
The fourth-order estimate is uniform in both shifts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {M : ℝ} {N : ℕ}

/-- One coordinate restriction with its actual derivative bound. -/
structure Line (f : ℝ → E) (M : ℝ) : Prop where
  periodic : Periodic f 1
  smooth : ContDiff ℝ 4 f
  bound : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ M

def sample (N : ℕ) (f : ℝ → E) (x : ℝ) := avg fun i : Fin N => f (x + (i.val:ℝ)/N)

theorem sample_periodic (hN : 0 < N) (hp : Periodic f 1) :
    Periodic (sample N f) (1/(N:ℝ)) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  intro x
  unfold sample avg
  congr 1
  let F : ℕ → E := fun i => f (x + (i:ℝ)/N)
  have he (i : ℕ) : f (x + 1/(N:ℝ) + (i:ℝ)/N) = F (i+1) := by
    unfold F
    rw [Nat.cast_succ]
    congr 1
    ring
  simp only [he]
  change (∑ i : Fin N, F (i.val+1)) = ∑ i : Fin N, F i.val
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1)),Fin.sum_univ_eq_sum_range F,
    ← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_range_sub]
  simp only [F,Nat.cast_zero,zero_div,add_zero,div_self hn,hp x,sub_self]

theorem sample_deriv (N : ℕ) (hd : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (sample N f) (sample N g x) x := by
  unfold sample avg
  apply HasDerivAt.const_smul
  refine HasDerivAt.fun_sum (A := fun i : Fin N => fun y => f (y+(i.val:ℝ)/N)) ?_
  exact fun i _ => (hd _).comp_add_const x ((i.val:ℝ)/N)

theorem Line.nonneg (h : Line f M) : 0 ≤ M := (norm_nonneg _).trans (h.bound 0)

theorem Line.sample_diff (h : Line f M) (hN : 0 < N) (x y : ℝ) :
    ‖sample N f x - sample N f y‖ ≤ M/(N:ℝ)^4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hd (j : ℕ) (hj : j < 4) (t : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f t) t := by
    rw [iteratedDeriv_succ]
    exact (h.smooth.differentiable_iteratedDeriv j (by exact_mod_cast hj) t).hasDerivAt
  have hb (t : ℝ) : ‖sample N (iteratedDeriv 4 f) t‖ ≤ M :=
    norm_avg_le fun _ => h.bound _
  have h₁ := sample_deriv N (hd 0 (by decide))
  rw [iteratedDeriv_zero] at h₁
  refine (fourth_oscillation (sample_periodic hN h.periodic) (one_div_pos.mpr hn)
    h₁ (sample_deriv N (hd 1 (by decide))) (sample_deriv N (hd 2 (by decide)))
    (sample_deriv N (hd 3 (by decide))) hb x y).trans_eq ?_
  rw [div_pow,one_pow,one_div,div_eq_mul_inv,mul_comm]

end UniqueCFT.Rigidity.Quadrature
end
