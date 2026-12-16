module

public import UniqueCFT.Entropy.Pressure.Envelope
public import UniqueCFT.Entropy.Pressure.Secant
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-!
# Convexity and the mixed finite difference from the first variation

Along a single direction the enlarged purification set makes the loss
slope nonincreasing. Applying the same comparison to two different base
profiles gives the mixed inequality even when the directions overlap.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Variation

open Geometry.Wedge Set Filter Topology
open scoped ENNReal

variable {J : Profile → ℝ} {p : Profile → Profile → ℝ≥0∞}
    {f g h : Profile} {a b : ℝ} (v : Variation J p)

include v

theorem ray_anti (hg : Direction g) (hf : Direction f) :
    AntitoneOn (fun s : ℝ => J (g+s • f)) (Ici 0) :=
  fun _ hs _ ht hst => v.anti (hg.add (hf.scale hs)) (hg.add (hf.scale ht))
    (add_le_add_right (hf.le_scale hst) _)

theorem pressure_anti (hg : Direction g) (hf : Direction f) :
    AntitoneOn (fun s : ℝ => p (g+s • f) f) (Ici 0) :=
  fun _ hs _ ht hst => v.nested (hg.add (hf.scale hs)) (hg.add (hf.scale ht)) hf
    (add_le_add_right (hf.le_scale hst) _)

theorem ray_limit (hg : Direction g) (hf : Direction f) (ha : 0 ≤ a) :
    Tendsto (quotient (fun t : ℝ => -J (g+t • f)) a) (𝓝[>] 0) (𝓝 (p (g+a • f) f)) := by
  apply (v.limit (hg.add (hf.scale ha)) hf).congr
  intro s
  simp only [quotient, secantRate, neg_sub_neg, add_smul, add_assoc]

theorem ray_chord (hg : Direction g) (hf : Direction f) (ha : 0 ≤ a) (hab : a < b) :
    p (g+b • f) f ≤ ENNReal.ofReal ((J (g+a • f)-J (g+b • f))/(b-a)) ∧
      ENNReal.ofReal ((J (g+a • f)-J (g+b • f))/(b-a)) ≤ p (g+a • f) f := by
  have hi : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  simpa only [Pi.neg_apply, neg_sub_neg] using chord_bounds hab
    ((v.continuous hg hf).neg.mono hi) ((v.pressure_anti hg hf).mono hi)
    (fun _ hx => v.ray_limit hg hf (ha.trans hx.1))

theorem rate_le (hg : Direction g) (hf : Direction f) (hb : 0 < b) :
    secantRate J g f b ≤ p g f := by
  simpa only [secantRate, zero_smul, add_zero, sub_zero] using (v.ray_chord hg hf le_rfl hb).2

theorem convex (hg : Direction g) (hf : Direction f) :
    ConvexOn ℝ (Ici 0) (fun s : ℝ => J (g+s • f)) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici 0)
  intro x y z hx _ hxy hyz
  have hy : 0 ≤ y := le_trans hx hxy.le
  have hm := ((v.ray_chord hg hf hy hyz).2).trans ((v.ray_chord hg hf hx hxy).1)
  have hn := div_nonneg (sub_nonneg.mpr (v.ray_anti hg hf hx hy hxy.le)) (sub_pos.mpr hxy).le
  have h := (ENNReal.ofReal_le_ofReal_iff hn).mp hm
  have hl := neg_le_neg h
  simpa only [← neg_div, neg_sub] using hl

theorem mixed_le (hg : Direction g) (hh : Direction h) (hf : Direction f) (hgh : g ≤ h) :
    J h - J (h+f) ≤ J g - J (g+f) := by
  have hi : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun _ hx => hx.1
  have e := chord_compare zero_lt_one ((v.continuous hg hf).neg.mono hi)
    ((v.continuous hh hf).neg.mono hi) ((v.ray_anti hg hf).neg.mono hi)
    ((v.pressure_anti hg hf).mono hi)
    (fun _ hx => v.ray_limit hg hf hx.1) (fun _ hx => v.ray_limit hh hf hx.1)
    (fun _ hx => v.nested (hg.add (hf.scale hx.1)) (hh.add (hf.scale hx.1)) hf
      (add_le_add_left hgh _))
  simpa only [Pi.neg_apply, neg_sub_neg, zero_smul, add_zero, one_smul] using e

theorem mixed (hg : Direction g) (hf : Direction f) (hh : Direction h) :
    J (g+f)+J (g+h) ≤ J g+J (g+f+h) := by
  have he := v.mixed_le hg (hg.add hf) hh (le_add_of_nonneg_right hf.nonneg)
  linarith only [he]

end UniqueCFT.Entropy.Pressure.Variation
end
