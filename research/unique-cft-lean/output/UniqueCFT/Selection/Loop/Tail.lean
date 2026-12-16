module

public import UniqueCFT.Selection.Loop.Upper
import Mathlib.MeasureTheory.Group.Integral

/-! A common envelope on negative time is enough. On that half-line
the kernel centered at any nonnegative time is bounded by the kernel
centered at zero. This removes small-lattice geometry from the
one-sided estimate whenever angular monotonicity is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real MeasureTheory Set Filter

def positiveTime (H : ℝ → ℝ) (u : ℝ) : ℝ := if 0 ≤ u then H u else 0

variable {G H W Y : ℝ → ℝ} {a b α A B D L t : ℝ}

theorem Weighted.positiveTime (h : Weighted α H t) : Weighted α (positiveTime H) t := by
  have hs : MeasurableSet {v : ℝ | 0 ≤ t + v} := measurableSet_le measurable_const
    (measurable_const.add measurable_id)
  unfold Weighted at *
  apply (h.indicator hs).congr
  filter_upwards with v
  simp [Set.indicator, Loop.positiveTime, mul_ite]

theorem kernel_past (hα : 0 < α) (ht : 0 ≤ t) {v : ℝ} (hv : t + v < 0) :
    timeKernel α v ≤ timeKernel α (t + v) := by
  have h : |t + v| ≤ |v| := by
    rw [abs_of_neg hv, abs_of_neg (by linarith : v < 0)]
    linarith only [ht]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hα.le))) (half_pos hα).le

theorem smooth_past (hα : 0 < α) (ht : 0 ≤ t)
    (hh : Weighted α H t) (hg : Weighted α G 0) (hle : ∀ᵐ u, H u ≤ G u) :
    smooth α H t ≤ smooth α (positiveTime H) t + smooth α (fun u => |G u|) 0 := by
  have hi : Integrable (fun v => timeKernel α v * |G v|) := by
    simpa only [Weighted, zero_add, abs_mul, abs_of_nonneg (timeKernel_nonneg hα _)]
      using Integrable.abs hg
  have hj := hi.comp_add_left t
  have hm : ∀ᵐ v, H (t + v) ≤ G (t + v) :=
    (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae hle
  unfold smooth
  simp only [zero_add]
  rw [← integral_add_left_eq_self (fun v => timeKernel α v * |G v|) t,
    ← integral_add hh.positiveTime hj]
  apply integral_mono_ae hh (Integrable.add hh.positiveTime hj)
  filter_upwards [hm] with v hv
  simp only [Pi.add_apply, positiveTime]
  split_ifs with hz
  · exact le_add_of_nonneg_right (mul_nonneg (timeKernel_nonneg hα _) (abs_nonneg _))
  · rw [mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left (hv.trans (le_abs_self _)) (timeKernel_nonneg hα _)).trans
      (mul_le_mul_of_nonneg_right (kernel_past hα ht (lt_of_not_ge hz)) (abs_nonneg _))

/-- Fixed-angle estimate based only on an anchor at times u ≥ 0.
G can be the raw reading at the upper edge of the fixed angle band. -/
theorem positive_upper (hα : 0 < α) (ht : 0 ≤ t) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hab : a ≤ b) (ha : -L ≤ a) (hc : b ≤ L)
    (hm : Measurable Y) (hp : ∀ u, 0 ≤ Y u) (hwp : ∀ u, 0 ≤ W u)
    (hy : Weighted α Y t) (hh : Weighted α H t) (hw : Weighted α W t)
    (hg : Weighted α G 0) (hle : ∀ᵐ u, H u ≤ G u)
    (hu : ∀ u, 0 ≤ u → H u ≤ A + B * (∫ s in a..b, Y (u + s)) + D * W u) :
    smooth α H t ≤ max 0 A + smooth α (fun u => |G u|) 0 +
      B * ((b - a) * (exp (α * L) * smooth α Y t)) + D * smooth α W t := by
  have he := extend_upper (H := positiveTime H) (E := 0) hp hwp hab hb hd
    (fun _ h => by simp [positiveTime, h.not_ge]) (fun u h => by simpa [positiveTime, h] using hu u h)
  have hh' := smooth_upper hα hb hab ha hc hm hp hy hh.positiveTime hw he
  linarith only [smooth_past hα ht hh hg hle, hh']

end UniqueCFT.Selection.Loop
end
