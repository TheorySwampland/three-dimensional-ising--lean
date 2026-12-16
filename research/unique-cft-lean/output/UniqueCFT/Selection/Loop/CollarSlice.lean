module

public import UniqueCFT.Selection.Loop.RollReceive
public import UniqueCFT.Entropy.Roll.CollarDifference
import Mathlib.Analysis.Real.Pi.Bounds

/-! Translate the difference of two angular readings as one positive
integrand. This keeps the sweep estimate uniform even for arbitrarily
small lower cutoffs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter Geometry.Roll.Slab Entropy Entropy.Sweep
open Geometry.Collar.Probe
open scoped NNReal

namespace Loop

variable {S : Finset Site → ℝ} {M b δ : ℝ}

theorem arc_order (hs : StripEntropy S M) (t : ℝ) (g : Valid b δ) {a : RollPoint}
    (hp : a.1.2 ∈ phases) (hz : a.2 ∈ goodPairs) :
    arcValue S t (2*b) a ≤ arcValue S t (2*δ) a := by
  have hr : 0 < (a.2.1-a.2.2)/2 := by linarith only [hz.2.1]
  have hg := ArcLoop.Gap.scaled (exp_pos (t+a.1.1)) hr
    (show (a.2.1-a.2.2)/2 ≤ 2*a.2.2 by linarith only [hz.2.2,hz.1.1])
  have hd : 2*δ ≤ 2*b := by linarith only [g.cut.2,g.width.1]
  have hb : 2*b ≤ π := by linarith only [g.width.2,pi_gt_three]
  unfold arcValue
  rw [Roll.interior_eq hs hg _ hb,Roll.interior_eq hs hg _ (hd.trans hb)]
  exact Geometry.Cap.antitone (ArcLoop.measureLoop_positive hs hg hr _ (Ioc_subset_Icc_self hp))
    ⟨by linarith only [g.cut.1],hd.trans hb⟩ ⟨by linarith only [g.width.1],hb⟩ hd

end Loop

namespace AngularProbe

open Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
  {S : Finset Site → ℝ} {M b δ τ h : ℝ} {L : ℝ≥0}

theorem Centered.collar_slice (hQ : Q.Centered) (hs : StripEntropy S M) (t : ℝ)
    (g : Short 1 b δ τ) (hL : LipschitzWith L Q.weight) (hh : 0 ≤ h)
    (hw : ∀ z, h*Q.weight z ≤ 1/8)
    (ht : ∀ z ∈ contacts, h*Q.weight z ≤ (z.1-z.2)/2*τ)
    (hl : h*L ≤ 1/2) {a : Pair} (hv : a.1 ∈ Icc (-1:ℝ) 1) (hp : a.2 ∈ phases) :
    h/(1+h*L*|-(Geometry.Collar.Probe.slope b δ)|) * (∫ z in contacts,
      Q.weight z * arcValue S t (2*δ) (a,z) - Q.weight z * arcValue S t (2*b) (a,z)) ≤
      ∫ z in contacts, Q.arcFlow S t (2*δ) h (-(Geometry.Collar.Probe.slope b δ)) (a,z) -
        Q.arcFlow S t (2*b) h (-(Geometry.Collar.Probe.slope b δ)) (a,z) := by
  let f := goodPairs.indicator (fun z => arcValue S t (2*δ) (a,z) - arcValue S t (2*b) (a,z))
  have hf : Measurable f :=
    ((arcValue_measurable hs t _).sub (arcValue_measurable hs t _)
      |>.comp measurable_prodMk_left).indicator goodPairs_measurable
  have hn (z : Pair) : 0 ≤ f z := by
    by_cases hz : z ∈ goodPairs
    · unfold f
      rw [Set.indicator_of_mem hz]
      exact sub_nonneg.mpr (arc_order hs t g.toValid hp hz)
    · exact (Set.indicator_of_notMem hz _).ge
  obtain ⟨B,hB,hu⟩ := arcValue_bounded hs.site t (2*δ)
  have hb (z : Pair) : |f z| ≤ B := by
    rw [abs_of_nonneg (hn z)]
    unfold f
    by_cases hz : z ∈ goodPairs
    · rw [Set.indicator_of_mem hz]
      exact (sub_le_self _ (arcValue_nonneg hs t (by linarith only [g.width.1]) hp hz)).trans
        ((le_abs_self _).trans (hu _ hv hz.2))
    · exact (Set.indicator_of_notMem hz _).trans_le hB.le
  have hk : |-(Geometry.Collar.Probe.slope b δ)| ≤ 1 := by
    rw [abs_neg,abs_of_pos g.toValid.slope_mem.1]
    exact g.toValid.slope_mem.2.le
  have he : (∫ z in contacts,
      Q.weight z * arcValue S t (2*δ) (a,z) - Q.weight z * arcValue S t (2*b) (a,z)) =
      ∫ z, Q.weight z * f z := by
    rw [← integral_indicator (show MeasurableSet contacts from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ contacts
    · unfold f
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem (contacts_good hz),mul_sub]
    · rw [Set.indicator_of_notMem hz,not_not.mp (mt hQ.weight_mem hz),zero_mul]
  have hi : (∫ z in contacts, Q.arcFlow S t (2*δ) h (-(Geometry.Collar.Probe.slope b δ)) (a,z) -
        Q.arcFlow S t (2*b) h (-(Geometry.Collar.Probe.slope b δ)) (a,z)) =
      ∫ z, ∫ s in (0:ℝ)..(h*Q.weight z), f (z + move (-(Geometry.Collar.Probe.slope b δ)) s) := by
    rw [← integral_indicator (show MeasurableSet contacts from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ contacts
    · have hr : 0 < (z.1-z.2)/2 := lt_of_lt_of_le (by norm_num) (contacts_radii hz).2.1
      have hw' := mul_nonneg hh (hQ.weight_nonneg z)
      have h' := Roll.unit_short g hr ⟨hw',ht z hz⟩
      rw [Set.indicator_of_mem hz]
      simp only [arcFlow,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
      rw [← intervalIntegral.integral_sub (Roll.interior_integrable hs h' _ _ _ _)
        (Roll.interior_integrable hs h' _ _ _ _), intervalIntegral.integral_of_le hw',
        intervalIntegral.integral_of_le hw']
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      unfold f
      rw [Set.indicator_of_mem (move_good hz hk ⟨hs'.1.le,hs'.2.trans (hw _)⟩)]
      simp only [arcValue, move_fst]
      simp only [move_snd,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
    · rw [Set.indicator_of_notMem hz,not_not.mp (mt hQ.weight_mem hz),mul_zero,
        intervalIntegral.integral_same]
  have he' := (mul_le_of_le_one_right (mul_nonneg hh L.coe_nonneg) hk).trans hl
  rw [he,hi]
  exact (shear hL hQ.weight_compact hQ.weight_nonneg hh
    (he'.trans_lt (by norm_num)) hf hn hb).1

end AngularProbe
end UniqueCFT.Selection
end
