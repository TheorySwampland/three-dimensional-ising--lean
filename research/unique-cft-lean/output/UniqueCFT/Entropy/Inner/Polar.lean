module

public import UniqueCFT.Entropy.Inner.Annulus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Polar area formula with the origin at the moving cap center
and angle measured from the upper vertical. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real
variable {l R r s θ b : ℝ} {f : ℂ → ℝ}

theorem radiusAt_capPoint (hr : 0 < r) (s θ : ℝ) :
    radiusAt (capPoint r s θ) s = r := by
  apply (sq_eq_sq₀ (show 0 ≤ radiusAt _ _ from norm_nonneg _) hr.le).mp
  rw [radiusAt_sq, capPoint_re, capPoint_im, add_sub_cancel_left, mul_pow, mul_pow,
    ← mul_add, sin_sq_add_cos_sq, mul_one]

private theorem integral_cap_polar (s : ℝ) (f : ℂ → ℝ) :
    (∫ z, f z) = ∫ p in polarCoord.target, p.1 * f (capPoint p.1 s p.2) := by
  let g (p : ℝ × ℝ) := f ((s : ℂ) + Complex.mk p.2 p.1)
  have he : (∫ z, f z) = ∫ p, g p := by
    rw [← integral_add_left_eq_self f (s : ℂ),
      ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    change (∫ x : ℝ × ℝ, f ((s : ℂ) + Complex.measurableEquivRealProd.symm x)
      ∂volume.prod volume) = _
    rw [← integral_prod_swap]
    rfl
  rw [he, ← integral_comp_polarCoord_symm g]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change p.1 * f ((s : ℂ) + Complex.mk (p.1 * sin p.2) (p.1 * cos p.2)) = _
  apply congrArg (fun z => p.1 * f z)
  apply Complex.ext <;> simp [capPoint]

theorem capPoint_annulus_iff (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) (l R s : ℝ) :
    capPoint r s θ ∈ capAnnulus l R s ↔ r ∈ Ico l R ∧ θ ∈ Ioo 0 π := by
  change s < (capPoint r s θ).re ∧ radiusAt (capPoint r s θ) s ∈ Ico l R ↔ _
  rw [radiusAt_capPoint hr, capPoint_re, lt_add_iff_pos_right,
    mul_pos_iff_of_pos_left hr, and_comm, Set.mem_Ioo, and_iff_left hθ.2]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => sin_pos_of_pos_of_lt_pi h hθ.2⟩
  exact lt_of_not_ge fun hn => h.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le hn hθ.1.le)

theorem integral_annulus (hl : 0 < l) (hR : l ≤ R) (s : ℝ) (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ b) :
    (∫ z in capAnnulus l R s, f z) =
      ∫ r in Ico l R, ∫ θ in Ioo 0 π, r * f (capPoint r s θ) := by
  let A := Ico l R ×ˢ Ioo 0 π
  let g (p : ℝ × ℝ) := p.1 * f (capPoint p.1 s p.2)
  have hm : MeasurableSet A := measurableSet_Ico.prod measurableSet_Ioo
  have hs : A ⊆ polarCoord.target :=
    fun _ hp => ⟨hl.trans_le hp.1.1, (neg_lt_zero.mpr pi_pos).trans hp.2.1, hp.2.2⟩
  have hg : Measurable g :=
    measurable_fst.mul (hf.comp (measurable_capPoint measurable_fst
      measurable_const measurable_snd))
  have hi : IntegrableOn g A := by
    have : IsFiniteMeasure (volume.restrict A) := by
      change IsFiniteMeasure ((volume.prod volume).restrict (Ico l R ×ˢ Ioo 0 π))
      rw [← Measure.prod_restrict]
      infer_instance
    refine Integrable.of_bound hg.aestronglyMeasurable (R*b) ?_
    filter_upwards [ae_restrict_mem hm] with p hp
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hl.trans_le hp.1.1)]
    exact mul_le_mul hp.1.2.le (hb _) (abs_nonneg _) (hl.le.trans hR)
  rw [← integral_indicator (window_capAnnulus _ _ _).measurable, integral_cap_polar s]
  have he : EqOn (fun p : ℝ × ℝ => p.1 * (capAnnulus l R s).indicator f (capPoint p.1 s p.2))
      (A.indicator g) polarCoord.target := by
    intro p hp
    have hiff : capPoint p.1 s p.2 ∈ capAnnulus l R s ↔ p ∈ A :=
      capPoint_annulus_iff hp.1 hp.2 _ _ _
    by_cases h : p ∈ A
    · exact (congrArg (fun x => p.1 * x) (indicator_of_mem (hiff.mpr h) f)).trans
        (indicator_of_mem h g).symm
    · simp only [indicator_of_notMem h, indicator_of_notMem (mt hiff.mp h), mul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet he,
    setIntegral_indicator hm, inter_eq_right.mpr hs]
  change (∫ p in Ico l R ×ˢ Ioo 0 π, g p ∂volume.prod volume) = _
  change Integrable g ((volume.prod volume).restrict (Ico l R ×ˢ Ioo 0 π)) at hi
  rw [← Measure.prod_restrict] at hi ⊢
  exact integral_prod g hi

end UniqueCFT.Entropy.Sweep.Inner
end
