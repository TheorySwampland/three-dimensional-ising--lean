module

public import StressTensor.IsingIII.Covariance.Joint.Test.Basic
import StressTensor.Ward.Taylor
import UniqueCFT.Analysis.HarmonicProfile

/-! A single derivative bound on the product space controls the Taylor
estimates on all vertical slices. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Joint.Test

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Ward (coefficient coefficient_neg line_deriv)
open scoped ContDiff

variable {H : Point 2 × Point 2 → ℝ}

private theorem slice (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (y : Point 2) :
    ∃ f : RealTest, (⇑f) = fun t => H (y, y + t) := by
  have hd : ContDiff ℝ ∞ (fun t => H (y, y + t)) :=
    hh.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
  have hs : HasCompactSupport (fun t => H (y, y + t)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.isCompact.image (continuous_snd.sub continuous_fst))
    intro t ht
    exact ⟨(y, y + t), subset_tsupport H ht, add_sub_cancel_left y t⟩
  exact ⟨hs.toSchwartzMap hd, rfl⟩

private theorem cubic (f : RealTest) {B : ℝ}
    (hB : ∀ z x, |coefficient f z x 4| ≤ B * ‖x‖ ^ 4) (x : Point 2) :
    |f x - (f 0 + coefficient f 0 x 1 + coefficient f 0 x 2 / 2 + coefficient f 0 x 3 / 6)| ≤
      B * ‖x‖ ^ 4 / 6 := by
  have hs : ContDiff ℝ ∞ (fun r : ℝ => f (0 + r • x)) :=
    f.smooth'.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin n (fun r : ℝ => f (0 + r • x)) (Set.Icc (0 : ℝ) 1) t =
        coefficient f (0 + t • x) x n := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hs.of_le (by simp)).contDiffAt ht, line_deriv]
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin 4 (fun r : ℝ => f (0 + r • x)) (Set.Icc (0 : ℝ) 1) t‖ ≤
        B * ‖x‖ ^ 4 := by
    rw [hd 4 t ht, Real.norm_eq_abs]
    exact hB _ _
  have h := taylor_mean_remainder_bound (n := 3) (hs.of_le (by simp)).contDiffOn
    (Set.right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb
  have h0 (n : ℕ) := hd n 0 (Set.left_mem_Icc.mpr zero_le_one)
  rw [taylorWithinEval_succ _ 2, taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0,
    taylor_within_zero_eval, h0 1, h0 2, h0 3] at h
  norm_num [Nat.factorial, smul_eq_mul, div_eq_inv_mul, Real.norm_eq_abs] at h ⊢
  exact h

private theorem estimate (f : RealTest) {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ n ≤ 4, ∀ z x, |coefficient f z x n| ≤ B * ‖x‖ ^ n) (x : Point 2) :
    |remainder f x| ≤ (2 * B + 1) * min (radius x ^ 4) (1 + radius x ^ 2) := by
  have hr := UniqueCFT.norm_le_euclidean_radius x
  rw [mul_min_of_nonneg _ _ (by positivity)]
  change |(f x + f (-x)) / 2 - f 0 - coefficient f 0 x 2 / 2| ≤ _
  apply le_min
  · have hp := abs_le.mp (cubic f (hB 4 le_rfl) x)
    have hn := abs_le.mp (cubic f (hB 4 le_rfl) (-x))
    rw [coefficient_neg, coefficient_neg, coefficient_neg, norm_neg] at hn
    refine le_trans ?_ (mul_le_mul (show B / 6 ≤ 2 * B + 1 by linarith only [hb])
      (pow_le_pow_left₀ (norm_nonneg _) hr 4) (by positivity) (by positivity))
    apply abs_le.mpr
    constructor
    · linarith only [hp.1, hn.1]
    · linarith only [hp.2, hn.2]
  have h0 (t : Point 2) : -B ≤ f t ∧ f t ≤ B := by
    simpa only [coefficient, iteratedFDeriv_zero_apply, pow_zero, mul_one]
      using abs_le.mp (hB 0 (by decide) t x)
  have h2 := abs_le.mp (hB 2 (by decide) 0 x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) 1)
    (show 0 ≤ 2 * B + 1 by positivity))
  have hx := sq_nonneg ‖x‖
  have hx' := mul_nonneg hb hx
  apply abs_le.mpr
  constructor
  · linarith only [(h0 x).1, (h0 (-x)).1, (h0 0).2, h2.2, hx, hx']
  · linarith only [(h0 x).2, (h0 (-x)).2, (h0 0).1, h2.1, hx, hx']

/-- One constant works for every center and every displacement. -/
theorem bound (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    ∃ M : ℝ, 0 < M ∧ ∀ y x : Point 2, |remainder (fun t => H (y, y + t)) x| ≤
      M * min (radius x ^ 4) (1 + radius x ^ 2) := by
  obtain ⟨B, hb, hB⟩ := hc.exists_bound_iteratedFDeriv hh 4
  refine ⟨2 * B + 1, by positivity, fun y x => ?_⟩
  obtain ⟨f, hf⟩ := slice hh hc y
  rw [← hf]
  refine estimate f hb (fun n hn z u => ?_) x
  rw [coefficient, hf, vertical hh, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ n H (y, y + z)).le_opNorm (fun _ => (0, u))).trans ?_
  have hu : ‖((0 : Point 2), u)‖ = ‖u‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [Fin.prod_const, hu]
  exact mul_le_mul_of_nonneg_right (hB n hn _) (by positivity)

end StressTensor.IsingIII.Covariance.Joint.Test
