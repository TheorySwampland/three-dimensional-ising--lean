module

public import UniqueCFT.Lattice.Report.Quantize
import Mathlib.Tactic.Linarith

/-! A finite positive exponential family replacing an additive Gaussian
observation. The original Gaussian reference measure is used on both
sides, with the second density constant on each quadrature cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory Filter ProbabilityTheory Observation
open scoped Classical Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] (q : SimpleFunc E E)

def normalizer (x : E) : ℝ :=
  (weights (stdGaussian E) q).mean (fun z => Gaussian.kernel x z.val)

theorem normalizer_pos (x : E) : 0 < normalizer q x :=
  Law.mean_pos _ (fun _ => Gaussian.kernel_pos _ _)

theorem continuous_normalizer : Continuous (normalizer q) :=
  continuous_finsetSum _ fun z _ => continuous_const.mul (Transfer.continuous_shift_kernel z.val)

/-- Conditional density on the quadrature alphabet relative to its weights. -/
def density (x y : E) : ℝ := Gaussian.kernel x y / normalizer q x

theorem density_pos (x y : E) : 0 < density q x y :=
  div_pos (Gaussian.kernel_pos _ _) (normalizer_pos _ _)

theorem continuous_density (y : E) : Continuous fun x => density q x y :=
  (Transfer.continuous_shift_kernel y).div (continuous_normalizer q) fun x => (normalizer_pos q x).ne'

theorem integral_density (x : E) :
    (∫ y, density q x (q y) ∂stdGaussian E) = 1 := by
  simp only [density]
  rw [integral_div, formula _ _ (Gaussian.kernel x)]
  exact div_self (normalizer_pos q x).ne'

/-- Normalization cancels the quadratic term of the Gaussian density.
Every letter therefore has a globally log-Lipschitz response. -/
def rule (x : E) : Law ↥(nodes (stdGaussian E) q) :=
  (weights (stdGaussian E) q).tilt _ (fun z => Gaussian.kernel_pos x z.val)

theorem rule_mass (x : E) (z : ↥(nodes (stdGaussian E) q)) :
    (rule q x).mass z = (weights (stdGaussian E) q).mass z * density q x z.val :=
  mul_div_assoc _ _ _

theorem continuous_rule (z : ↥(nodes (stdGaussian E) q)) :
    Continuous fun x => (rule q x).mass z := by
  simp_rw [rule_mass]
  exact continuous_const.mul (continuous_density q z.val)

variable [BorelSpace E]

theorem normalizer_tendsto (x : E) :
    Tendsto (fun n => normalizer (rounded E n) x) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (rounded_L1 x)
  rw [Real.dist_eq, normalizer, ← formula _ _ (Gaussian.kernel x), ← Gaussian.integral_kernel x,
    ← integral_sub (integrable_sample _ _ (Gaussian.kernel x)) (Gaussian.integrable_kernel x)]
  exact abs_integral_le_integral_abs

theorem density_tendsto (x y : E) :
    Tendsto (fun n => density (rounded E n) x (rounded E n y))
      atTop (𝓝 (Gaussian.kernel x y)) := by
  simpa only [div_one] using!
    (((Gaussian.continuous_kernel x).tendsto y).comp (rounded_tendsto y)).div
      (normalizer_tendsto x) one_ne_zero

/-- Distance to the Gaussian report before its alphabet is hidden. -/
def cost (x : E) : ℝ :=
  ∫ y, |Gaussian.kernel x y - density q x (q y)| ∂stdGaussian E

omit [BorelSpace E] in
theorem cost_nonneg (x : E) : 0 ≤ cost q x := integral_nonneg fun _ => abs_nonneg _

theorem cost_le (x : E) : cost q x ≤ 2 := by
  have hi := Gaussian.integrable_kernel x
  have hj := integrable_sample (stdGaussian E) q (density q x)
  refine (integral_mono (hi.sub hj).abs (hi.add hj) (fun y => ?_)).trans ?_
  · exact (abs_sub _ _).trans_eq (congrArg₂ (· + ·)
      (abs_of_pos (Gaussian.kernel_pos _ _)) (abs_of_pos (density_pos _ _ _)))
  · rw [integral_add' hi hj, Gaussian.integral_kernel, integral_density]
    norm_num

end UniqueCFT.Report.Quadrature
end
