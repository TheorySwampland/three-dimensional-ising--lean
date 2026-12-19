module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Finiteness

/-! The planar nearest-site partition on a positive mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Slice

open MeasureTheory

/-- Round the two transverse coordinates independently. -/
def roundPlane (a : ℝ) (p : ℝ × ℝ) : ℤ × ℤ := (round (p.1 / a), round (p.2 / a))

/-- The planar step function of an absolutely summable table is
integrable, with one factor of the mesh area for each site. -/
theorem integral_roundPlane {a : ℝ} (ha : 0 < a) (f : ℤ × ℤ → ℝ)
    (hf : Summable (fun z => |f z|)) :
    Integrable (fun p : ℝ × ℝ => f (roundPlane a p)) volume ∧
    (∫ p : ℝ × ℝ, f (roundPlane a p)) = a ^ 2 * ∑' z, f z := by
  let E (z : ℤ × ℤ) := {p : ℝ × ℝ | roundPlane a p = z}
  let I (n : ℤ) := Set.Ico (((n : ℝ) - 1 / 2) * a) (((n : ℝ) + 1 / 2) * a)
  have cell (z : ℤ × ℤ) : E z = I z.1 ×ˢ I z.2 := by
    ext p
    simp only [E, Set.mem_ofPred_eq, roundPlane, Prod.ext_iff, round_eq_iff, Set.mem_Ico,
      le_div_iff₀ ha, div_lt_iff₀ ha, Set.mem_prod, I]
  have hm (z : ℤ × ℤ) : MeasurableSet (E z) := by
    rw [cell]
    exact measurableSet_Ico.prod measurableSet_Ico
  have hv (z : ℤ × ℤ) : volume (E z) = ENNReal.ofReal a ^ 2 := by
    have width (t : ℝ) : (t + 1 / 2) * a - (t - 1 / 2) * a = a := by ring
    rw [cell, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [I, Real.volume_Ico, width, sq]
  have hc (g : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
      Set.EqOn (fun p => g (roundPlane a p)) (fun _ => g z) (E z) :=
    fun _ hp => congrArg g hp
  have he (g : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
      (∫ p in E z, g (roundPlane a p)) = a ^ 2 * g z := by
    rw [setIntegral_congr_fun (hm z) (hc g z), setIntegral_const, Measure.real, hv,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
  have hi (z : ℤ × ℤ) : IntegrableOn (fun p => f (roundPlane a p)) (E z) volume :=
    (integrableOn_const (C := f z) (by rw [hv]; finiteness)).congr_fun (hc f z).symm (hm z)
  have hs : Summable (fun z => ∫ p in E z, ‖f (roundPlane a p)‖) := by
    refine (hf.mul_left (a ^ 2)).congr fun z => ?_
    simpa only [Real.norm_eq_abs] using (he (fun w => |f w|) z).symm
  have hU : ⋃ z, E z = Set.univ :=
    Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr ⟨roundPlane a p, rfl⟩
  have hd : Pairwise (fun z w => Disjoint (E z) (E w)) :=
    fun _ _ h => Set.pairwiseDisjoint_fiber (roundPlane a) Set.univ
      (Set.mem_univ _) (Set.mem_univ _) h
  have h := integrableOn_iUnion_of_summable_integral_norm hi hs
  refine ⟨by simpa only [hU, integrableOn_univ] using h, ?_⟩
  simpa only [hU, Measure.restrict_univ, he f, tsum_mul_left] using integral_iUnion hm hd h

end StressTensor.IsingIII.Covariance.Slice
end
