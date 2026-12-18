module

public import StressTensor.Ward.Test
public import Mathlib.Analysis.Calculus.Taylor

/-! Taylor estimates on a physical cell. The constants are global
Schwartz seminorms of the prescribed tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open QFTInfra.Foundation QFTModel.Ising3D Set
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff

def coefficient (f : RealTest) (x u : Point 2) (n : ℕ) : ℝ :=
  iteratedFDeriv ℝ n f x (fun _ => u)

theorem coefficient_bound (f : RealTest) (x u : Point 2) (n : ℕ) :
    |coefficient f x u n| ≤ SchwartzMap.seminorm ℝ 0 n f * ‖u‖ ^ n := by
  have ht := (iteratedFDeriv ℝ n f x).le_opNorm (fun _ => u)
  rw [coefficient, ← Real.norm_eq_abs]
  refine ht.trans ?_
  simp only [Fin.prod_const]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f n x)
    (pow_nonneg (norm_nonneg u) _)

theorem coefficient_neg (f : RealTest) (x u : Point 2) (n : ℕ) :
    coefficient f x (-u) n = (-1 : ℝ) ^ n * coefficient f x u n := by
  have h := (iteratedFDeriv ℝ n f x).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => u)
  simpa only [coefficient, neg_one_smul, Fin.prod_const, smul_eq_mul] using h

theorem line_deriv (f : RealTest) (x u : Point 2) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun r : ℝ => f (x + r • u)) t = coefficient f (x + t • u) u n := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let g := fun y => f (x + y)
  have hg : ContDiff ℝ ∞ g := f.smooth'.comp (contDiff_const.add contDiff_id)
  have ht : T 1 = u := one_smul ℝ u
  change iteratedDeriv n (g ∘ T) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, T.iteratedFDeriv_comp_right hg _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [coefficient, g, ht, iteratedFDeriv_comp_add_left]
  rfl

private theorem within (f : RealTest) (x u : Point 2) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (fun r : ℝ => f (x + r • u)) (Icc (0 : ℝ) 1) t =
      coefficient f (x + t • u) u n := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) _ ht, line_deriv]
  exact ((f.smooth _).comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt

theorem bound_taylor (f : RealTest) (x u : Point 2) (n : ℕ) :
    |f (x + u) - taylorWithinEval (fun r : ℝ => f (x + r • u)) n (Icc 0 1) 0 1| ≤
      SchwartzMap.seminorm ℝ 0 (n+1) f * ‖u‖ ^ (n+1) / (n.factorial : ℝ) := by
  have hs : ContDiff ℝ ∞ (fun r : ℝ => f (x + r • u)) :=
    f.smooth'.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (n+1) (fun r : ℝ => f (x + r • u)) (Icc (0 : ℝ) 1) t‖ ≤
        SchwartzMap.seminorm ℝ 0 (n+1) f * ‖u‖ ^ (n+1) := by
    rw [within f x u (n+1) ht, Real.norm_eq_abs]
    exact coefficient_bound _ _ _ _
  simpa only [one_smul, sub_zero, one_pow, mul_one, Real.norm_eq_abs] using
    taylor_mean_remainder_bound (n := n) (hs.of_le (by simp)).contDiffOn
      (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb

theorem first_bound (f : RealTest) (x u : Point 2) :
    |f (x + u) - (f x + fderiv ℝ f x u)| ≤
      SchwartzMap.seminorm ℝ 0 2 f * ‖u‖ ^ 2 := by
  have h := bound_taylor f x u 1
  rw [taylorWithinEval_succ _ 0, taylor_within_zero_eval,
    within f x u 1 (left_mem_Icc.mpr zero_le_one)] at h
  simpa only [coefficient, iteratedFDeriv_one_apply, zero_smul, add_zero, Nat.cast_zero,
    zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, inv_one,
    sub_zero, one_pow, one_smul, div_one] using h

theorem second_bound (f : RealTest) (x u : Point 2) :
    |f (x + u) - (f x + fderiv ℝ f x u + coefficient f x u 2 / 2)| ≤
      SchwartzMap.seminorm ℝ 0 3 f * ‖u‖ ^ 3 / 2 := by
  have h := bound_taylor f x u 2
  rw [taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0, taylor_within_zero_eval,
    within f x u 1 (left_mem_Icc.mpr zero_le_one),
    within f x u 2 (left_mem_Icc.mpr zero_le_one)] at h
  norm_num [coefficient, iteratedFDeriv_one_apply, Nat.factorial, smul_eq_mul, div_eq_inv_mul] at h ⊢
  exact h

end StressTensor.Ward
end
