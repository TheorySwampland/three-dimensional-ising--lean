module

public import UniqueCFT.Entropy.Inner.Crown.SweepRoot
public import UniqueCFT.Geometry.Crown.SweepJacobian
public import UniqueCFT.Entropy.Inner.Polygon.Measurable
import Mathlib.Tactic.FunProp

/-! Fixed-tangency estimate for the actual entropy on the common
circular arc. The measured area controls the unweighted integral with
loss at most eight times the square of the polygon index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e r M : ℝ} {g : Layout} {S : Finset Site → ℝ}

theorem Track.arc_bound (h : g.Track n N b e) (hs : StripEntropy S M)
    (hr : r ∈ Ioo b e) :
    seamCost S r (g.span r) (rounded n (g.span r) r) (cut n) / r ∈
      Icc 0 (8*(n:ℝ)^2 * (∫ θ in Ioo 0 (cut n), r*g.speed θ * g.amount S b (g.tip r θ))) := by
  have hr' := Ioo_subset_Icc_self hr
  have hc : Continuous (fun θ => r*g.speed θ) := by unfold speed; fun_prop
  have ht : Measurable (fun θ => g.amount S b (g.tip r θ)) :=
    (g.measurable_amount S b).comp (g.continuous_tip.measurable.comp
      (measurable_const.prodMk measurable_id))
  have hi : IntegrableOn (fun θ => r*g.speed θ * g.amount S b (g.tip r θ))
      (Ioo 0 (cut n)) := by
    have hj : IntegrableOn (fun θ => r*g.speed θ) (Ioo 0 (cut n)) :=
      (hc.integrableOn_Icc (a := 0) (b := cut n)).mono_set Ioo_subset_Icc_self
    have hk := hj.bdd_mul (c := 2*M) ht.aestronglyMeasurable
      (.of_forall fun θ => by rw [Real.norm_eq_abs]; exact g.amount_bound hs.site b _)
    simpa only [IntegrableOn,mul_comm] using hk
  constructor
  · exact div_nonneg (integral_nonneg (h.seam_nonneg hs hr')) (h.pos hr').le
  rw [seamCost,← integral_div,← integral_const_mul]
  refine integral_mono_ae
    ((integrable_seam hs.site (open_rounded _ _ _) _ _ _).div_const _)
    (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact h.tip_bound hs hr hθ

theorem Track.seam_integral (h : g.Track n N b e) (hs : StripEntropy S M) :
    IntegrableOn (fun r => seamCost S r (g.span r) (rounded n (g.span r) r) (cut n) / r)
      (Icc b e) ∧
    (∫ r in Icc b e, seamCost S r (g.span r) (rounded n (g.span r) r) (cut n) / r) ≤
      8*(n:ℝ)^2 * (∫ ω, cmi S (sites ω (g.upperPart b)) (sites ω (g.stadium b))
        (sites ω (g.outerPart b)) ∂law) := by
  have hf : IntegrableOn (g.amount S b) (g.area n b e) := by
    have : IsFiniteMeasure (volume.restrict (g.area n b e)) :=
      isFiniteMeasure_restrict.mpr h.window_area.bounded.measure_lt_top.ne
    exact Integrable.of_bound (g.measurable_amount S b).aestronglyMeasurable (2*M)
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact g.amount_bound hs.site b z)
  obtain ⟨hi,he⟩ := h.integral_area hf
  have hu := hi.const_mul (8*(n:ℝ)^2)
  have hh := (ae_restrict_mem (μ := volume) (s := Ioo b e) measurableSet_Ioo).mono
    fun _ hr => h.arc_bound hs hr
  have hn := h.large
  have hc : Continuous g.span := by unfold span; fun_prop
  have hm : Measurable (fun r => seamCost S r (g.span r) (rounded n (g.span r) r) (cut n) / r) :=
    (measurable_seamCost S (by omega : 0 < n) hc continuous_id (cut n)).div measurable_id
  have hj := hu.mono_nonneg hm.aestronglyMeasurable (hh.mono fun _ hw => hw.1)
    (hh.mono fun _ hw => hw.2)
  rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine ⟨hj,(integral_mono_ae hj hu (hh.mono fun _ hw => hw.2)).trans ?_⟩
  rw [integral_const_mul,← he]
  exact mul_le_mul_of_nonneg_left (h.amount_le_cmi hs) (by positivity)

end UniqueCFT.Geometry.Crown.Layout
end
