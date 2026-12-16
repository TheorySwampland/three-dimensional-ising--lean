module

public import UniqueCFT.Entropy.Inner.Far.Layer
public import UniqueCFT.Entropy.Inner.Polar
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Linarith

/-! Polar integration on a complete layer of the disk. The radius
is the clock for the simultaneous changes of the two wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set MeasureTheory Metric Real

variable {S : Finset Site → ℝ} {M m t s : ℝ}

theorem capPoint_norm (hr : 0 < s) (θ : ℝ) : ‖capPoint s 0 θ‖ = s := by
  simpa only [radiusAt,Complex.ofReal_zero,sub_zero] using radiusAt_capPoint hr 0 θ

private theorem polar_entrance (f : ℂ → ℝ) :
    (∫ z, f z) = ∫ p in polarCoord.target, p.1 * f (capPoint p.1 0 p.2) := by
  let g (p : ℝ × ℝ) := f (Complex.mk p.2 p.1)
  have he : (∫ z, f z) = ∫ p, g p := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    change (∫ x : ℝ × ℝ, f (Complex.measurableEquivRealProd.symm x) ∂volume.prod volume) = _
    rw [← integral_prod_swap]
    rfl
  rw [he, ← integral_comp_polarCoord_symm g]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change p.1 * f (Complex.mk (p.1 * sin p.2) (p.1 * cos p.2)) = _
  simp only [capPoint, zero_add]

theorem layer_polar (hs : 0 < s) (ht : s ≤ t) {f : ℂ → ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ M) :
    (∫ z in layer s t, f z) = ∫ r in Ico s t, r * ∫ θ in Ioo (-π) π, f (capPoint r 0 θ) := by
  let A := Ico s t ×ˢ Ioo (-π) π
  let g (p : ℝ × ℝ) := p.1 * f (capPoint p.1 0 p.2)
  have hm : MeasurableSet A := measurableSet_Ico.prod measurableSet_Ioo
  have hu : A ⊆ polarCoord.target := fun _ hp => ⟨hs.trans_le hp.1.1,hp.2⟩
  have hg : Measurable g := measurable_fst.mul
    (hf.comp (measurable_capPoint measurable_fst measurable_const measurable_snd))
  have hi : IntegrableOn g A (volume.prod volume) := by
    have : IsFiniteMeasure ((volume.prod volume).restrict A) := by
      unfold A
      rw [← Measure.prod_restrict]
      infer_instance
    refine Integrable.of_bound hg.aestronglyMeasurable (t*M) ?_
    filter_upwards [ae_restrict_mem hm] with p hp
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hs.trans_le hp.1.1)]
    exact mul_le_mul hp.1.2.le (hb _) (abs_nonneg _) (hs.le.trans ht)
  rw [← integral_indicator (window_layer s t).measurable,polar_entrance]
  have he : EqOn (fun p : ℝ × ℝ => p.1 * (layer s t).indicator f (capPoint p.1 0 p.2))
      (A.indicator g) polarCoord.target := by
    intro p hp
    have hiff : capPoint p.1 0 p.2 ∈ layer s t ↔ p ∈ A := by
      rw [layer_iff, capPoint_norm hp.1]
      exact (and_iff_left hp.2).symm
    simp only [indicator,hiff,g,mul_ite,mul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet he,
    setIntegral_indicator hm, inter_eq_right.mpr hu]
  change (∫ p in A, g p ∂volume.prod volume) = _
  rw [show A = _ ×ˢ _ from rfl, setIntegral_prod _ hi]
  simp only [g,integral_const_mul]

def arcEntry (S : Finset Site → ℝ) (m ξ w l r : ℝ) :=
  ∫ θ in Ioo (-π) π, fourPrice S (back m ξ r) (outgoing m ξ w l r) (capPoint r 0 θ)

theorem layer_arcEntry (h : StripEntropy S M) (hs : 0 < s) (ht : s ≤ t) (m ξ w l : ℝ) :
    (∫ r in Ico s t, r * arcEntry S m ξ w l r) =
      ∫ z in layer s t, fourPrice S (back m ξ ‖z‖) (outgoing m ξ w l ‖z‖) z := by
  have hP := Moving.compose (window_back m ξ) (back_graph m ξ) measurable_norm
  have hR := Moving.compose (window_outgoing m ξ w l) (outgoing_graph m ξ w l) measurable_norm
  rw [layer_polar hs ht (hP.four_measurable hR S) (fun _ => four_bound h.site _ _ _)]
  refine setIntegral_congr_fun measurableSet_Ico fun r hr => ?_
  simp only [arcEntry,capPoint_norm (hs.trans_le hr.1)]

end UniqueCFT.Entropy.Sweep.Inner.Far
end
