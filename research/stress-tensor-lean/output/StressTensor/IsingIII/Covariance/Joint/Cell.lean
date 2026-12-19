module

public import StressTensor.IsingIII.Covariance.Cell
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Round

/-! Integration on a pair of independent nearest-site cells. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Joint

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

/-- Integrate the absolutely summable two-site table one coordinate
at a time. Each nearest-site cube contributes its own volume factor. -/
theorem integral_roundPair {a : ℝ} (ha : 0 < a) (f : Site × Site → ℝ)
    (hf : Summable (fun z => |f z|)) :
    Integrable (fun p : Point 2 × Point 2 => f (roundSite a p.1, roundSite a p.2)) volume ∧
    (∫ p : Point 2 × Point 2, f (roundSite a p.1, roundSite a p.2)) = a ^ 6 * ∑' z, f z := by
  have hm : Measurable (roundSite a) := by
    apply Measurable.of_eval
    intro i
    simp only [roundSite, round_eq]
    have he : Measurable (fun x : Point 2 => x i) := measurable_pi_apply i
    exact Int.measurable_floor.comp ((he.div_const a).add_const (1 / 2 : ℝ))
  have hp : Measurable (fun p : Point 2 × Point 2 => f (roundSite a p.1, roundSite a p.2)) :=
    (measurable_of_countable f).comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))
  obtain ⟨hr, hs⟩ := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf
  have row (z : Site) := integral_roundSite ha (fun w => f (z, w)) (hr z)
  have row_abs (z : Site) :
      (∫ y, |f (z, roundSite a y)|) = a ^ 3 * ∑' w, |f (z, w)| :=
    (integral_roundSite ha (fun w => |f (z, w)|) (hr z).abs).2
  rw [Measure.volume_eq_prod]
  have hi : Integrable (fun p : Point 2 × Point 2 => f (roundSite a p.1, roundSite a p.2))
      (volume.prod volume) := by
    refine (integrable_prod_iff hp.aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (row (roundSite a x)).1, ?_⟩
    simp only [Real.norm_eq_abs, row_abs]
    exact (integral_roundSite ha _ hs.abs).1.const_mul _
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [fun z => (row z).2]
  rw [integral_const_mul, (integral_roundSite ha _ hf.of_abs.prod.abs).2,
    ← mul_assoc, ← pow_add, hf.of_abs.tsum_prod]

end StressTensor.IsingIII.Covariance.Joint
