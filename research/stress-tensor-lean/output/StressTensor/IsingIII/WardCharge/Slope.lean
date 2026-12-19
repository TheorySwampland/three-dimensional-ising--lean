module

public import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! The weight of a cubic magnetic pair from its finite-radius Ward derivative. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge

open Filter
open scoped Topology

/-- The one-sided Cauchy mean value argument uses the derivative of the
exact numerator at positive radii. It requires only convergence of the
two normalized readings, without any derivative estimate on the error. -/
theorem cubic_weight {F G : ℝ → ℝ} {a b : ℝ}
    (hF : Tendsto F (𝓝[>] 0) (𝓝 a)) (hG : Tendsto G (𝓝[>] 0) (𝓝 b))
    (hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt (fun s => s ^ 3 * F s) (r ^ 2 * G r) r) :
    b = 3 * a := by
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun r : ℝ => r ^ 3) (𝓝[>] 0) (𝓝 0) := by simpa using ht.pow 3
  have hn : Tendsto (fun r => r ^ 3 * F r) (𝓝[>] 0) (𝓝 0) := by simpa using hc.mul hF
  have hq : Tendsto (fun r => r ^ 2 * G r / (3 * r ^ 2)) (𝓝[>] 0) (𝓝 (b / 3)) := by
    refine (hG.div_const 3).congr' ?_
    filter_upwards [hp] with r hr
    rw [mul_comm 3, mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  have hcube (r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), 3 * r ^ 2 ≠ 0 :=
    hp.mono fun r hr => mul_ne_zero (by norm_num) (pow_ne_zero 2 hr.ne')
  have hlim := HasDerivAt.lhopital_zero_nhdsGT (f' := fun r => r ^ 2 * G r)
    (g' := fun r => 3 * r ^ 2) hd (Eventually.of_forall hcube) hne hn hc hq
  have he : b / 3 = a := by
    refine tendsto_nhds_unique (hlim.congr' ?_) hF
    filter_upwards [hp] with r hr
    exact mul_div_cancel_left₀ _ (pow_ne_zero 3 hr.ne')
  rw [mul_comm]
  exact (div_eq_iff (by norm_num : (3 : ℝ) ≠ 0)).mp he

end StressTensor.IsingIII.WardCharge
