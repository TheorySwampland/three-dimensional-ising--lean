module

public import UniqueCFT.Analysis.Rigidity.Approx.Evaluation
public import UniqueCFT.Analysis.Rigidity.Approx.Derivative
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Varying one coordinate cancels the terms independent of that
coordinate. Reindexing the remaining terms by removing one occurrence
gives precisely the coefficients of the formal partial derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Axis

open MvPowerSeries Finset Filter
open scoped Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def line (i : σ) (x : σ → ℝ) (t : ℝ) := x + t • Pi.single i (1:ℝ)

def term (f : MvPowerSeries σ ℂ) (d : σ →₀ ℕ) (x : σ → ℝ) :=
  coeff d f * ∏ i, (x i : ℂ)^d i

def difference (f : MvPowerSeries σ ℂ) (i : σ) (x : σ → ℝ) (d : σ →₀ ℕ) (t : ℝ) :=
  term f (d+Finsupp.single i 1) (line i x t) - term f (d+Finsupp.single i 1) x

omit [Fintype σ] in
theorem line_zero (i : σ) (x : σ → ℝ) : line i x 0 = x := by simp [line]

omit [Fintype σ] in
theorem line_apply (i : σ) (x : σ → ℝ) (t : ℝ) : line i x t i = x i + t := by
  simp [line]

theorem prod_line (i : σ) (x : σ → ℝ) (t : ℝ) (d : σ →₀ ℕ) :
    (∏ j, (line i x t j : ℂ)^d j) =
      ((x i + t : ℝ) : ℂ)^d i * ∏ j ∈ univ.erase i, (x j : ℂ)^d j := by
  rw [← mul_prod_erase _ _ (mem_univ i),line_apply]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [line,Pi.single_eq_of_ne (mem_erase.mp hj).1]

theorem independent (f : MvPowerSeries σ ℂ) (i : σ) (x : σ → ℝ) (t : ℝ)
    (d : σ →₀ ℕ) (h : d i = 0) :
    term f d (line i x t) = term f d x := by
  have he := prod_line i x 0 d
  rw [line_zero,h,pow_zero] at he
  rw [term,term,prod_line,h,pow_zero,he]

theorem derivative (f : MvPowerSeries σ ℂ) (i : σ) (x : σ → ℝ) (d : σ →₀ ℕ)
    (t : ℝ) :
    HasDerivAt (difference f i x d) (term (pderiv i f) d (line i x t)) t := by
  have he (w : ℝ) :
      term f (d+Finsupp.single i 1) (line i x w) =
      coeff (d+Finsupp.single i 1) f * (((x i + w : ℝ) : ℂ)^(d i+1) *
        ∏ j ∈ univ.erase i, (x j : ℂ)^d j) := by
    rw [term,prod_line,Finsupp.add_apply,Finsupp.single_eq_same]
    congr 2
    apply prod_congr rfl
    intro j hj
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (mem_erase.mp hj).1,add_zero]
  have ha : HasDerivAt (fun w => ((x i + w : ℝ) : ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).const_add (x i)).ofReal_comp
  have hb := (((ha.fun_pow (d i+1)).mul_const
    (∏ j ∈ univ.erase i, (x j : ℂ)^d j)).const_mul
    (coeff (d+Finsupp.single i 1) f)).sub_const (term f (d+Finsupp.single i 1) x)
  unfold difference
  simp only [he]
  rw [term,term,coeff_pderiv,prod_line]
  convert hb using 1 <;> first | rfl | (simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]; ring)

theorem sum_difference (f : MvPowerSeries σ ℂ) (i : σ) (x : σ → ℝ) (t : ℝ)
    (hx : Summable (fun d => term f d x))
    (ht : Summable (fun d => term f d (line i x t))) :
    (∑' d, difference f i x d t) = eval f (line i x t) - eval f x := by
  have hi : Function.Injective (fun d : σ →₀ ℕ => d+Finsupp.single i 1) :=
    fun _ _ h => add_right_cancel h
  refine (hi.tsum_eq (f := fun d => term f d (line i x t)-term f d x) ?_).trans
    (ht.tsum_sub hx)
  intro d hd
  have hh : d i ≠ 0 := by
    intro he
    exact hd (sub_eq_zero.mpr (independent f i x t d he))
  exact ⟨d-Finsupp.single i 1,tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hh))⟩

end UniqueCFT.Rigidity.Approx.Axis
end
