module

public import UniqueCFT.Entropy.Inner.Clock
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! One-root change of variables from horizontal entry to radial entry.
The Jacobian is the horizontal component of the outward normal, the
small factor at either tip of the cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {z : ℂ} {s U l R : ℝ}

/-- Radius at which a cap centered at s reaches the prescribed point. -/
def radiusAt (z : ℂ) (s : ℝ) := ‖z - (s : ℂ)‖

theorem radiusAt_sq (z : ℂ) (s : ℝ) :
    radiusAt z s ^ 2 = (z.re-s)^2 + z.im^2 := by
  rw [radiusAt, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem radiusAt_sqrt (z : ℂ) (s : ℝ) :
    radiusAt z s = Real.sqrt ((z.re-s)^2 + z.im^2) := by
  rw [← radiusAt_sq, Real.sqrt_sq (show 0 ≤ radiusAt z s from norm_nonneg _)]

theorem radiusAt_pos (hs : s < z.re) : 0 < radiusAt z s := by
  rw [radiusAt_sqrt]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hs)) (sq_nonneg _))

theorem chord_radiusAt (hs : s < z.re) : chord (radiusAt z s) z.im = z.re - s := by
  rw [chord, radiusAt_sq, add_sub_cancel_right, Real.sqrt_sq (sub_nonneg.mpr hs.le)]

theorem capTime_radiusAt (hs : s < z.re) : capTime (radiusAt z s) z = s := by
  rw [capTime, chord_radiusAt hs, sub_sub_cancel]

theorem radiusAt_deriv (hs : s < z.re) :
    HasDerivAt (radiusAt z) ((s-z.re) / radiusAt z s) s := by
  have hn : (z.re-s)^2 + z.im^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hs)) (sq_nonneg _)).ne'
  have he : radiusAt z = fun t => Real.sqrt ((z.re-t)^2 + z.im^2) := funext (radiusAt_sqrt z)
  rw [he]
  convert (((((hasDerivAt_id' s).const_sub z.re).pow 2).add_const (z.im^2)).sqrt hn) using 1
  simp only [Pi.pow_apply]
  ring

/-- If the cost of a cap entry multiplied by the normal component is
bounded by the radial charge at its entry time, the same inequality
holds after integration. No regularity of the charges is required
beyond integrability. -/
theorem change_le {f g : ℝ → ℝ} (hf : IntegrableOn f (Ico l R))
    (hg : IntegrableOn g (Icc 0 U)) (hn : ∀ t ∈ Icc 0 U, 0 ≤ g t)
    (hsupp : ∀ r ∈ Ico l R, f r ≠ 0 → |z.im| < r ∧ capTime r z ∈ Icc 0 U)
    (hdom : ∀ r ∈ Ico l R, f r ≠ 0 → chord r z.im / r * f r ≤ g (capTime r z)) :
    (∫ r in Ico l R, f r) ≤ ∫ s in Icc 0 U, g s := by
  let E := Icc (0 : ℝ) U ∩ Iio z.re
  let F := (Ico l R).indicator f
  have hE : MeasurableSet E := measurableSet_Icc.inter measurableSet_Iio
  have hsub : E ⊆ Icc (0 : ℝ) U := inter_subset_left
  have hi : InjOn (radiusAt z) E := by
    intro a ha b hb he
    exact (capTime_radiusAt ha.2).symm.trans
      ((congrArg (fun r => capTime r z) he).trans (capTime_radiusAt hb.2))
  have hd (s : ℝ) (hs : s ∈ E) :
      HasDerivWithinAt (radiusAt z) ((s-z.re) / radiusAt z s) E s :=
    (radiusAt_deriv hs.2).hasDerivWithinAt
  have hz (r : ℝ) (hr : r ∉ radiusAt z '' E) : F r = 0 := by
    by_cases h : r ∈ Ico l R
    · rw [show F r = f r from indicator_of_mem h _]
      by_contra hne
      obtain ⟨hy, ht⟩ := hsupp r h hne
      exact hr ⟨capTime r z, ⟨ht, cap_time_lt_re hy⟩, cap_center_norm hy⟩
    · exact indicator_of_notMem h _
  have hfi : Integrable F := hf.integrable_indicator measurableSet_Ico
  have hj := (integrableOn_image_iff_integrableOn_abs_deriv_smul hE hd hi F).mp hfi.integrableOn
  rw [← integral_indicator measurableSet_Ico, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_image_eq_integral_abs_deriv_smul hE hd hi F]
  refine (setIntegral_mono_on hj (hg.mono_set hsub) hE ?_).trans
    (setIntegral_mono_set hg ((ae_restrict_mem measurableSet_Icc).mono hn)
      (Eventually.of_forall fun _ hx => hsub hx))
  intro s hs
  have h0 := hn s hs.1
  by_cases hr : radiusAt z s ∈ Ico l R
  · rw [show F (radiusAt z s) = f (radiusAt z s) from indicator_of_mem hr _]
    by_cases he : f (radiusAt z s) = 0
    · rwa [he, smul_zero]
    have he' := hdom _ hr he
    rw [capTime_radiusAt hs.2, chord_radiusAt hs.2] at he'
    rw [smul_eq_mul, abs_div, abs_of_pos (radiusAt_pos hs.2), abs_sub_comm, abs_of_pos
      (sub_pos.mpr (show s < z.re from hs.2))]
    exact he'
  · rwa [show F (radiusAt z s) = 0 from indicator_of_notMem hr _, smul_zero]

end UniqueCFT.Entropy.Sweep.Inner
end
