module

public import UniqueCFT.Entropy.Roll.Scale
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! At the initial disk, deleting either the open or closed disk from
the observed wing has the same averaged information. This permits the
exact open-wing convention in the field transfer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Metric MeasureTheory Geometry

variable {S : Finset Site → ℝ} {M N R : ℝ} {U V : Set ℂ}

theorem magnify_disk (hn : 0 < N) (R : ℝ) :
    magnify N (ball 0 R) = ball 0 (N*R) := by
  rw [magnify,Metric.smul_image_ball hn.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hn]

theorem magnify_strip (hn : 0 < N) (U : Set ℂ) (R : ℝ) :
    magnify N (U \ closedBall 0 R) = magnify N U \ closedBall 0 (N*R) := by
  rw [magnify,magnify,image_sdiff (smul_right_injective ℂ hn.ne'),
    Metric.smul_image_closedBall hn.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hn]

private theorem reading_ae (hs : StripEntropy S M) (hu : Window U) (hv : Window V)
    (he : U =ᵐ[volume] V) : planeReading S U = planeReading S V := by
  have ha := average_abs_sub_le hs.site hu hv
  rw [measureReal_def,measureReal_def,(ae_eq_set.mp he).1,(ae_eq_set.mp he).2,
    ENNReal.toReal_zero,add_zero,zero_mul] at ha
  rw [planeReading_eq hu,planeReading_eq hv]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ha)

theorem strip_disk (hs : StripEntropy S M) (R : ℝ) (hu : Window U) (hv : Window V) :
    conditional (planeReading S) (ball 0 R) U V =
      conditional (planeReading S) (ball 0 R) (U \ closedBall 0 R) V := by
  have hb := window_ball (0:ℂ) R
  have hc := hu.sdiff (window_closedBall 0 R)
  have he : (ball 0 R ∪ U) =ᵐ[volume] (ball 0 R ∪ (U \ closedBall 0 R)) := by
    have hn : ∀ᵐ z : ℂ, z ∉ sphere (0 : ℂ) R := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using volume.addHaar_sphere (0 : ℂ) R
    filter_upwards [hn] with z hz
    simp only [mem_sphere] at hz
    simp only [mem_union,mem_sdiff,mem_closedBall,mem_ball,le_iff_lt_or_eq,hz,or_false]
    tauto
  have he' : (ball 0 R ∪ U ∪ V) =ᵐ[volume] (ball 0 R ∪ (U \ closedBall 0 R) ∪ V) := by
    filter_upwards [he] with z hz
    exact or_congr hz Iff.rfl
  rw [conditional,conditional,reading_ae hs (hb.union hu) (hb.union hc) he,
    reading_ae hs ((hb.union hu).union hv) ((hb.union hc).union hv) he']

theorem rescale_conditional (hs : StripEntropy S M) (hk : 0 < N) (hu : Window U) (hv : Window V) :
    conditional (planeReading S) (ball 0 N) (magnify N U) (magnify N V) =
      Curve.reading S N (ball 0 1) (U \ closedBall 0 1) V := by
  rw [Curve.reading,magnify_disk hk,magnify_strip hk,mul_one]
  exact strip_disk hs N (hu.magnify hk) (hv.magnify hk)

end UniqueCFT.Entropy.Sweep.Roll
end
