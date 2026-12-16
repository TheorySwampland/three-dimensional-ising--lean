module

public import UniqueCFT.Entropy.Inner.Radial.Center
public import UniqueCFT.Entropy.Inner.Radial.Jacobian
public import UniqueCFT.Entropy.Inner.Radial.Regular
import Mathlib.MeasureTheory.Integral.Prod

/-! The integral across one swept arc becomes a radius integral. The
conditioning polygon stays fixed, so only the root moves. At the matching
radius all interior angles avoid ties for almost every orientation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set Geometry.Polygon MeasureTheory Filter
open scoped Topology

/-- Area density of one family of arcs, with the conditioning window
held at the radius r and the roots evaluated at radius t. -/
def arcDensity (S : Finset Site → ℝ) (n : ℕ) (q r t : ℝ) :=
  ∫ θ in Ioo 0 (turn n), (t * radialWeight n θ) *
    rootCost S (centered n q r) (radialChart n q (t,θ))

variable {S : Finset Site → ℝ} {M q r s u : ℝ} {n : ℕ}

theorem continuous_radialWeight (n : ℕ) : Continuous (radialWeight n) :=
  (continuous_const.mul continuous_sin).sub (continuous_const.sub continuous_cos)

private theorem integrable_chart (h : StripEntropy S M) (n : ℕ) (q r s u : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 * radialWeight n p.2) *
      rootCost S (centered n q r) (radialChart n q p))
      (Ioc s u ×ˢ Ioo 0 (turn n)) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ => p.1 * radialWeight n p.2) :=
    continuous_fst.mul ((continuous_radialWeight n).comp continuous_snd)
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * radialWeight n p.2)
      (Ioc s u ×ˢ Ioo 0 (turn n)) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  refine hi.mul_bdd (c := M) ?_ (.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact rootCost_bound h.site _ _)
  exact (measurable_rootCost S (K := fun _ => centered n q r)
    (measurable_snd (window_centered n q r).measurable)
    (continuous_radialChart n q).measurable).aestronglyMeasurable

theorem arcDensity_intervalIntegrable (h : StripEntropy S M) (n : ℕ) (q r s u : ℝ) :
    IntervalIntegrable (arcDensity S n q r) volume s u := by
  have hi (a b : ℝ) : IntegrableOn (arcDensity S n q r) (Ioc a b) := by
    have hi := integrable_chart h n q r a b
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  exact ⟨hi s u, hi u s⟩

theorem arcDensity_integral (h : StripEntropy S M) (hn : 2 ≤ n) (q r : ℝ)
    (hs : 0 < s) (hu : s ≤ u) :
    (∫ z in radialChart n q '' (Ioc s u ×ˢ Ioo 0 (turn n)), rootCost S (centered n q r) z) =
      ∫ t in s..u, arcDensity S n q r t := by
  rw [radialChart_integral hn q hs, intervalIntegral.integral_of_le hu]
  exact setIntegral_prod _ (integrable_chart h n q r s u)

theorem arcDensity_continuousAt (h : StripEntropy S M) (hn : 2 ≤ n)
    (hr : 0 < r) (hq : r < q) : ContinuousAt (arcDensity S n q r) r := by
  let F (t θ : ℝ) := (t * radialWeight n θ) * rootCost S (centered n q r)
    (radialChart n q (t,θ))
  have hc (t : ℝ) : Measurable (F t) :=
    (measurable_const.mul (continuous_radialWeight n).measurable).mul
      (measurable_rootCost S (K := fun _ => centered n q r)
        (measurable_snd (window_centered n q r).measurable)
        ((continuous_radialChart n q).measurable.comp (measurable_const.prodMk measurable_id)))
  have hw : IntegrableOn (radialWeight n) (Ioo 0 (turn n)) :=
    ((continuous_radialWeight n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  apply tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := F r) (μ := volume.restrict (Ioo 0 (turn n)))
    (fun θ => (|r| + 1) * |radialWeight n θ| * M)
  · exact .of_forall fun t => (hc t).aestronglyMeasurable
  · filter_upwards [(tendsto_id (x := 𝓝 r)).abs.eventually (gt_mem_nhds (lt_add_one |r|))]
      with t (ht : |t| < |r| + 1)
    refine .of_forall fun θ => ?_
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))
      (rootCost_bound h.site _ _) (abs_nonneg _) (mul_nonneg
        ((abs_nonneg t).trans ht.le) (abs_nonneg _))
  · exact (hw.abs.const_mul _).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hl : 0 ≤ side n q r := mul_nonneg (mul_nonneg zero_le_two
      ((half_pos (turn_half hn).1).le.trans (tan_bounds hn).1)) (sub_nonneg.mpr hq.le)
    have hz : Tendsto (fun t => radialChart n q (t,θ) - radialVertex n q r)
        (𝓝 r) (𝓝 (capPoint r 0 θ)) := by
      have hm := ((continuous_radialChart n q).comp
        (continuous_id.prodMk (continuous_const (y := θ)))).continuousAt (x := r)
      simpa only [Function.comp_def, id_eq, radialChart, add_sub_cancel_left] using
        (hm.tendsto.sub_const (radialVertex n q r))
    unfold F
    simp_rw [rootCost_centered]
    have ha := (rootCost_continuous_arc h hn hl hr hθ).tendsto.comp hz
    have he : radialChart n q (r,θ) - radialVertex n q r = capPoint r 0 θ :=
      add_sub_cancel_left _ _
    rw [he]
    exact (tendsto_id.mul_const _).mul ha

theorem arcDensity_self (S : Finset Site → ℝ) (n : ℕ) (q r : ℝ) :
    arcDensity S n q r r = r * ∫ θ in Ioo 0 (turn n), radialWeight n θ *
      rootCost S (rounded n (side n q r) r) (capPoint r 0 θ) := by
  simp only [arcDensity, rootCost_centered, radialChart, add_sub_cancel_left, mul_assoc,
    integral_const_mul]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
