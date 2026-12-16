module

public import UniqueCFT.Entropy.Inner.Chart
import Mathlib.MeasureTheory.Group.Integral

/-! Change of variables for a cap moving at constant horizontal speed.
A slice at height y is a horizontal interval translated by its half-chord. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

variable {f : ℂ → ℝ} {b r v : ℝ}

private theorem slice (f : ℂ → ℝ) (r v y : ℝ) :
    (∫ x : ℝ, (wing r 0 v).indicator f (Complex.mk x y)) =
      (Ioo (-r) r).indicator
        (fun y => ∫ s in Ico 0 v, f (Complex.mk (s + chord r y) y)) y := by
  rw [← integral_add_right_eq_self
    (fun x => (wing r 0 v).indicator f (Complex.mk x y)) (chord r y)]
  have he (s : ℝ) : Complex.mk (s + chord r y) y ∈ wing r 0 v ↔
      |y| < r ∧ s ∈ Ico 0 v := by
    rw [mem_right_wing, capTime]
    simp only [add_sub_cancel_right, Set.mem_Ico]
  by_cases hy : |y| < r
  · rw [indicator_of_mem (show y ∈ Ioo (-r) r from abs_lt.mp hy),
      ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards with s
    simp only [indicator, he, hy, true_and]
  · rw [indicator_of_notMem (show y ∉ Ioo (-r) r from mt abs_lt.mpr hy)]
    apply integral_eq_zero_of_ae
    filter_upwards with s
    exact indicator_of_notMem (mt (fun h => ((he s).mp h).1) hy) _

theorem integral_wing_vertical (r v : ℝ) (hf : IntegrableOn f (wing r 0 v)) :
    (∫ z in wing r 0 v, f z) =
    ∫ y in Ioo (-r) r, ∫ s in Ico 0 v, f (Complex.mk (s + chord r y) y) := by
  let g := (wing r 0 v).indicator f ∘ Complex.measurableEquivRealProd.symm
  have hi : Integrable g (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
        (hf.integrable_indicator (window_wing _ _ _).measurable)
  have he : (∫ z in wing r 0 v, f z) = ∫ p, g p ∂volume.prod volume := by
    rw [← integral_indicator (window_wing _ _ _).measurable,
      ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  rw [he, integral_prod_symm g hi, ← integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (.of_forall fun y => slice f r v y)

/-- The horizontal sweep recovers the cap density with its exact
Jacobian, including the two distinct orientations above and below the axis. -/
theorem integral_wing (hr : 0 < r) (v : ℝ) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ b) :
    (∫ z in wing r 0 v, f z) =
      ∫ s in Ico 0 v, ∫ θ in Ioo 0 π, r * sin θ * f (capPoint r s θ) := by
  have : IsFiniteMeasure (volume.restrict (wing r 0 v)) :=
    isFiniteMeasure_restrict.mpr (window_wing _ _ _).bounded.measure_lt_top.ne
  have hi : IntegrableOn f (wing r 0 v) := Integrable.of_bound hf.aestronglyMeasurable b
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _)
  have hm : Measurable (fun p : ℝ × ℝ => f (Complex.mk (p.2 + chord r p.1) p.1)) :=
    hf.comp (Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_snd.add ((continuous_chord r).measurable.comp measurable_fst)).prodMk
        measurable_fst))
  have hj : Integrable (fun p : ℝ × ℝ => f (Complex.mk (p.2 + chord r p.1) p.1))
      ((volume.restrict (Ioo (-r) r)).prod (volume.restrict (Ico 0 v))) :=
    Integrable.of_bound hm.aestronglyMeasurable b
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  rw [integral_wing_vertical _ _ hi, integral_integral_swap hj]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [integral_vertical hr]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  dsimp only [capPoint]
  rw [chord_capPoint hr.le (Ioo_subset_Icc_self hθ)]

end UniqueCFT.Entropy.Sweep.Inner
end
