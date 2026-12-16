module

public import UniqueCFT.Entropy.Loop.Corner.StripCost
import Mathlib.Tactic.Linarith

/-! The horizontal force on a bounded front in a semi-infinite strip
equals the strip entropy per unit length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Filter TwoSided Flux Inner.Polygon
open scoped Topology

variable {S : Finset Site → ℝ} {M H Y C : ℝ} {f : ℝ → ℝ}

private def centered (Y : ℝ) (f : ℝ → ℝ) (y : ℝ) := -f (Y-y)

private theorem mem_centered (hY : 2*Y = H) (y : ℝ) :
    Y-y ∈ Ioo 0 H ↔ |y| < Y := by
  rw [mem_Ioo,abs_lt]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

private theorem centered_untied (hY : 2*Y = H) (hf : Measurable (centered Y f))
    (hC : ∀ y, |y| < Y → |centered Y f y| < C) (ht : UntiedFront H f) :
    Untied (active (centered Y f) univ Y) (clock (centered Y f)) := by
  have hm : QuasiMeasurePreserving (fun z : ℂ => Y-z.im) volume volume :=
    (volume.measurePreserving_sub_left Y).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_snd.comp
        Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving)
  have ha := hm.ae ((ae_restrict_iff' measurableSet_Ioo).mp ht)
  filter_upwards [ae_restrict_of_ae ha,
    ae_restrict_mem (active_window MeasurableSet.univ hf hC).measurable] with z hz hz'
  filter_upwards [hz ((mem_centered hY z.im).mpr hz'.2.1)] with a hu i hi hi' he
  have hw := (mem_centered hY _).mpr hi'.2.1
  have hx := hu i hi
  simp only [Complex.add_im,Complex.add_re] at hw hx
  rw [show -(-(Y-z.im) + (rotation a (embed i)).im) =
      Y - (z.im + (rotation a (embed i)).im) by linarith] at hx
  apply hx hw
  simp only [clock,centered,Complex.add_re,Complex.add_im] at he
  linarith only [he]

private theorem centered_read (S : Finset Site → ℝ) (f : ℝ → ℝ) (hY : 2*Y = H) (y : ℝ) :
    rootCost S (front H f) (Complex.mk (-f (Y-y)) (-(Y-y))) =
      readAt S Y (centered Y f) (chart (centered Y f)) y := by
  have ht (w : ℂ) : w + Complex.mk 0 (-Y) ∈ front H f ↔
      w ∈ chart (centered Y f) ∩ Flux.window Y := by
    simp only [front,chart,Flux.window,mem_inter_iff,mem_ofPred_eq,Complex.add_im,
      Complex.add_re,add_zero,show -(w.im + -Y) = Y-w.im by linarith,mem_centered hY,centered]
    exact and_comm
  have hz : Complex.mk (-f (Y-y)) (-(Y-y)) =
      Complex.mk (centered Y f y) y + Complex.mk 0 (-Y) := by
    apply Complex.ext <;> simp [centered]
    linarith
  rw [hz]
  exact inside_translate S _ ht _

theorem front_integral (hs : StripEntropy S M) (hH : 0 < H) (hf : Measurable f)
    (hB : ∃ B, ∀ y ∈ Ioo 0 H, |f y| ≤ B) (ht : UntiedFront H f) :
    (∫ y in Ioo (0:ℝ) H, rootCost S (front H f) (Complex.mk (-f y) (-y))) = stripRate S H := by
  let Y := H/2
  have hY : 2*Y = H := by unfold Y; linarith
  have hp : 0 < Y := by linarith
  obtain ⟨B,hB⟩ := hB
  have hm : Measurable (centered Y f) := (hf.comp (measurable_const.sub measurable_id')).neg
  have hb (y : ℝ) (hy : |y| < Y) : |centered Y f y| < B+1 := by
    rw [centered,abs_neg]
    exact (hB _ ((mem_centered hY y).mpr hy)).trans_lt (lt_add_one _)
  have hh := chart_integral hs hp hm hb (centered_untied hY hm hb ht)
  rw [hY] at hh
  have he := intervalIntegral.integral_comp_sub_left (a := -Y) (b := Y)
    (fun y => rootCost S (front H f) (Complex.mk (-f y) (-y))) Y
  rw [sub_self,show Y - -Y = H by linarith,
    intervalIntegral.integral_of_le (by linarith : -Y ≤ Y),
    intervalIntegral.integral_of_le hH.le] at he
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←he,←hh,setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact integral_congr_ae (Eventually.of_forall fun y => centered_read S f hY y)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
