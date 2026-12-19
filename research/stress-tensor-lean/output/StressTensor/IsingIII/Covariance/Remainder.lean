module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition
import StressTensor.Ward.Taylor
import UniqueCFT.Analysis.HarmonicProfile

/-! A smooth compactly supported test has a fourth-order zero after
symmetrization and subtraction of its constant and quadratic terms.
The global estimate also controls the quadratic growth at infinity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Ward (coefficient coefficient_bound coefficient_neg bound_taylor first_bound
  line_deriv)
open scoped ContDiff

/-- Even part of a test with its constant and quadratic Taylor terms removed. -/
def remainder (h : Point 2 → ℝ) (x : Point 2) : ℝ :=
  (h x + h (-x)) / 2 - h 0 - iteratedFDeriv ℝ 2 h 0 (fun _ => x) / 2

theorem continuous_remainder (h : Point 2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    Continuous (remainder h) := by
  have hc : Continuous (fun x : Point 2 => iteratedFDeriv ℝ 2 h 0 (fun _ => x)) :=
    (iteratedFDeriv ℝ 2 h 0).cont.comp (continuous_pi fun _ => continuous_id)
  exact (((hh.continuous.add (hh.continuous.comp continuous_neg)).div_const 2).sub
    (continuous_const (y := h 0))).sub (hc.div_const 2)

private theorem cubic_bound (f : RealTest) (x : Point 2) :
    |f x - (f 0 + coefficient f 0 x 1 + coefficient f 0 x 2 / 2 + coefficient f 0 x 3 / 6)| ≤
      SchwartzMap.seminorm ℝ 0 4 f * ‖x‖ ^ 4 / 6 := by
  have hc (n : ℕ) : iteratedDerivWithin n (fun r : ℝ => f (0 + r • x))
      (Set.Icc (0 : ℝ) 1) 0 = coefficient f 0 x n := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) _
      (Set.left_mem_Icc.mpr zero_le_one), line_deriv, zero_smul, add_zero]
    exact ((f.smooth _).comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
  have hb := bound_taylor f 0 x 3
  rw [taylorWithinEval_succ _ 2, taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0,
    taylor_within_zero_eval, hc 1, hc 2, hc 3] at hb
  norm_num [Nat.factorial, smul_eq_mul, div_eq_inv_mul] at hb ⊢
  exact hb

/-- The odd Taylor coefficients cancel between opposite directions. -/
private theorem quartic_bound (f : RealTest) (x : Point 2) :
    |remainder f x| ≤ SchwartzMap.seminorm ℝ 0 4 f / 6 * ‖x‖ ^ 4 := by
  have hp := abs_le.mp (cubic_bound f x)
  have hn := abs_le.mp (cubic_bound f (-x))
  rw [coefficient_neg, coefficient_neg, coefficient_neg, norm_neg] at hn
  change |(f x + f (-x)) / 2 - f 0 - coefficient f 0 x 2 / 2| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [hp.1, hn.1]
  · linarith only [hp.2, hn.2]

/-- The first-order estimate also gives a global quadratic bound. -/
private theorem quadratic_bound (f : RealTest) (x : Point 2) :
    |remainder f x| ≤ (3 / 2) * SchwartzMap.seminorm ℝ 0 2 f * ‖x‖ ^ 2 := by
  have hp := abs_le.mp (first_bound f 0 x)
  have hn := abs_le.mp (first_bound f 0 (-x))
  have hc := abs_le.mp (coefficient_bound f 0 x 2)
  rw [zero_add] at hp
  rw [zero_add, map_neg (fderiv ℝ f 0), norm_neg] at hn
  change |(f x + f (-x)) / 2 - f 0 - coefficient f 0 x 2 / 2| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [hp.1, hn.1, hc.2]
  · linarith only [hp.2, hn.2, hc.1]

/-- One constant controls the fourth-order zero and the far-field growth
in the Euclidean radius used by the stress two-point function. -/
theorem remainder_bound (h : Point 2 → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Point 2,
      |remainder h x| ≤ M * min (radius x ^ 4) (1 + radius x ^ 2) := by
  let f : RealTest := hc.toSchwartzMap hh
  let M := max 1 (max (SchwartzMap.seminorm ℝ 0 4 f / 6)
    ((3 / 2) * SchwartzMap.seminorm ℝ 0 2 f))
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  refine ⟨M, hM, fun x => ?_⟩
  rw [mul_min_of_nonneg _ _ hM.le]
  have hr := UniqueCFT.norm_le_euclidean_radius x
  refine le_min ((quartic_bound f x).trans ?_) ((quadratic_bound f x).trans ?_)
  · exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (pow_le_pow_left₀ (norm_nonneg _) hr 4) (by positivity) hM.le
  · exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      ((pow_le_pow_left₀ (norm_nonneg _) hr 2).trans (le_add_of_nonneg_left zero_le_one))
      (sq_nonneg _) hM.le

end StressTensor.IsingIII.Covariance
end
