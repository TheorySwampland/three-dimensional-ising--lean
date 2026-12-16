module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
public import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Formal partial differentiation preserves convergence. Halving
the radius absorbs the linear growth of each coefficient multiplier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries
open scoped Classical

variable {σ : Type} {f : MvPowerSeries σ ℂ} {r C : ℝ}

theorem Bound.pderiv (h : Bound f Finsupp.degree r C) (hr : 0 < r) (i : σ) :
    Bound (MvPowerSeries.pderiv i f) Finsupp.degree (r/2) (C/r) := by
  intro t
  apply (le_div_iff₀ hr).mpr
  rw [Finset.sum_mul]
  refine le_trans ?_ (h (t.image fun d => d + Finsupp.single i 1))
  rw [Finset.sum_image (fun _ _ _ _ he => add_right_cancel he)]
  refine Finset.sum_le_sum fun d _ => ?_
  have hn : ‖(d i : ℂ)+1‖ ≤ (2:ℝ)^d.degree := by
    rw [← Nat.cast_one (R := ℂ),← Nat.cast_add,Complex.norm_natCast]
    have hd : d i + 1 ≤ 2^d.degree :=
      Nat.succ_le_of_lt ((Finsupp.le_degree i d).trans_lt d.degree.lt_two_pow_self)
    exact_mod_cast hd
  rw [coeff_pderiv,norm_mul,map_add,Finsupp.degree_single,pow_succ]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
      (pow_nonneg (half_pos hr).le _)) hr.le).trans_eq ?_
  rw [mul_assoc _ ((2:ℝ)^d.degree),← mul_pow,mul_div_cancel₀ _ two_ne_zero,mul_assoc]

theorem Conv.pderiv (h : Conv f) (i : σ) : Conv (MvPowerSeries.pderiv i f) := by
  obtain ⟨r,hr,C,hb⟩ := h
  exact ⟨r/2,half_pos hr,C/r,hb.pderiv hr i⟩

end UniqueCFT.Rigidity.Approx
end
