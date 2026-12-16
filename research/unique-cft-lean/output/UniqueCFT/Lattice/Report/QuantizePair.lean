module

public import UniqueCFT.Lattice.Report.QuantizeLimit
public import UniqueCFT.Lattice.Report.Pairing
import Mathlib.Tactic.Ring

/-! Replace a continuous Gaussian readout by normalized finite quadrature.
The bound holds for every pair of bounded tests simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory Filter ProbabilityTheory Observation
open scoped Classical

variable {E X : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] (q : SimpleFunc E E)
  (p : Law X) (S T : X → E) {f g : X → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem paired_gaussian (f g : X → ℝ) (y : E) :
    p.paired (fun x => Gaussian.kernel (S x) y) f g =
      Sharp.posteriorProduct p.mass S f g y := by
  have he (v : X → ℝ) :
      p.mean (fun x => Gaussian.kernel (S x) y * v x) = Mixture.density (p.mass * v) S y :=
    Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  rw [Law.paired, he, he]
  rfl

theorem pairing_rule (f g : X → ℝ) :
    p.pairing (rule q ∘ T) f g =
      ∫ y, p.paired (fun x => density q (T x) (q y)) f g ∂stdGaussian E := by
  rw [Law.pairing_sum, formula _ q (fun y => p.paired (fun x => density q (T x) y) f g)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.comp_apply, rule_mass]
  exact p.paired_scale (fun x => density_pos q (T x) y.val) f g (Law.positive _ y)

variable [BorelSpace E]

theorem integral_cost_bound (x z : E) :
    (∫ y, |Gaussian.kernel x y - density q z (q y)| ∂stdGaussian E) ≤
      Transfer.shiftDistance x z + cost q z := by
  have hi := Gaussian.integrable_kernel x
  have hj := Gaussian.integrable_kernel z
  have hk := integrable_sample (stdGaussian E) q (density q z)
  rw [Transfer.shiftDistance, cost, ← integral_add (hi.sub' hj).abs (hj.sub' hk).abs]
  exact integral_mono (hi.sub' hk).abs ((hi.sub' hj).abs.add (hj.sub' hk).abs)
    fun _ => abs_sub_le _ _ _

theorem pairing_difference (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |(∫ y, Sharp.posteriorProduct p.mass S f g y ∂stdGaussian E) -
      p.pairing (rule q ∘ T) f g| ≤
      3 * p.mean (fun x => Transfer.shiftDistance (S x) (T x) + cost q (T x)) := by
  have hi := Sharp.integrable_posteriorProduct (fun x => (p.positive x).le) p.total hf hg S
  have hj := integrable_sample (stdGaussian E) q (fun y =>
    p.paired (fun x => density q (T x) y) f g)
  let d := fun x y => |Gaussian.kernel (S x) y - density q (T x) (q y)|
  have hd (x) : Integrable (d x) (stdGaussian E) :=
    ((Gaussian.integrable_kernel _).sub' (integrable_sample _ _ (density _ _))).abs
  have hb : Integrable (fun y => p.mean (fun x => d x y)) (stdGaussian E) :=
    integrable_finsetSum _ fun x _ => (hd x).const_mul _
  rw [pairing_rule, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi.sub' hj).abs
    (hb.const_mul 3) ?_).trans ?_)
  · intro y
    dsimp only
    rw [← paired_gaussian]
    exact p.paired_sub (fun _ => Gaussian.kernel_pos _ _) (fun _ => density_pos _ _ _) hf hg
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show (fun y => p.mean fun x => d x y) = (fun y => ∑ x, p.mass x * d x y) from rfl,
    integral_finsetSum _ fun x _ => (hd x).const_mul _]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_cost_bound q _ _) (p.positive x).le

end UniqueCFT.Report.Quadrature
end
