module

public import UniqueCFT.Conformal.Modular.Inclusion.AxisBase
public import UniqueCFT.Conformal.Modular.Inclusion.AxisUnique
public import UniqueCFT.Conformal.Domain.Tube
import Mathlib.Tactic.Linarith

/-!
# Positive energy of the shift of a half-sided inclusion

The initial logarithmic chart gives a contraction at every positive
height and continuous boundary values up to time one. Comparing the
chart to its real translates on a common ray gives the full boundary,
including the branch point.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E}
    (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (hs : HalfSided M N)

open Diamond.Domain Complex Filter
open scoped Topology

private theorem initialAxis_translate_cont (s t : ℝ) (ht : t - s < 1) (v : E) :
    ContinuousWithinAt (fun z => shift hin hs s (initialAxis hin (z - s) v)) edge t := by
  have he := initialAxis_cont hin v ht
  rw [ofReal_sub] at he
  refine (shift hin hs s).continuous.continuousAt.comp_continuousWithinAt ?_
  exact he.comp_of_eq (continuous_id.sub continuous_const).continuousWithinAt
    (fun z hz => by change 0 ≤ (z - s).im; simpa using (show 0 ≤ z.im from hz)) rfl

include hs in
/-- Equality with every horizontal translate, obtained from a common
real ray where the two logarithmic charts are regular. -/
theorem initialAxis_translate (s : ℝ) {z : ℂ} (hz : 0 < z.im) (v : E) :
    initialAxis hin z v = shift hin hs s (initialAxis hin (z - s) v) := by
  let B := (shift hin hs s).toContinuousLinearEquiv.toContinuousLinearMap
  have hh : DifferentiableOn ℂ (fun w : ℂ => initialAxis hin (w - s) v)
      EOW.UpperHalfPlane := by
    refine (initialAxis_hol hin v).comp (differentiable_id.sub_const (s : ℂ)).differentiableOn ?_
    intro w hw
    change 0 < (w - s).im
    simpa using (show 0 < w.im from hw)
  refine unique_on_ray (b := min 1 (1+s)) (initialAxis_hol hin v)
    (B.differentiable.comp_differentiableOn hh) ?_ ?_ ?_ hz
  · exact fun t ht => initialAxis_cont hin v (lt_min_iff.mp ht).1
  · exact fun t ht => initialAxis_translate_cont hin hs s t
      (sub_lt_iff_lt_add.mpr (lt_min_iff.mp ht).2) v
  · intro t ht
    change initialAxis hin t v = shift hin hs s (initialAxis hin ((t : ℂ) - s) v)
    rw [← ofReal_sub, initialAxis_real hin hs (lt_min_iff.mp ht).1,
      initialAxis_real hin hs (sub_lt_iff_lt_add.mpr (lt_min_iff.mp ht).2),
      shift_add, show s + (t - s) = t by linarith]

def shiftContinuation (z : ℂ) : E →L[ℂ] E :=
  if 0 < z.im then initialAxis hin z
  else (shift hin hs z.re).toContinuousLinearEquiv.toContinuousLinearMap

theorem shiftContinuation_real (t : ℝ) (x : E) :
    shiftContinuation hin hs t x = shift hin hs t x := by
  rw [shiftContinuation, ite_eq_right (by simp), ofReal_re]
  rfl

theorem shiftContinuation_hol (v : E) :
    DifferentiableOn ℂ (fun z => shiftContinuation hin hs z v) EOW.UpperHalfPlane :=
  (initialAxis_hol hin v).congr fun z hz => by
    rw [shiftContinuation, ite_eq_left (show 0 < z.im from hz)]

theorem shiftContinuation_chart (s : ℝ) {z : ℂ} (hz : 0 ≤ z.im) (hr : z.re - s < 1) (v : E) :
    shiftContinuation hin hs z v = shift hin hs s (initialAxis hin (z - s) v) := by
  rcases hz.eq_or_lt with he | hp
  · have he' : (z.re : ℂ) = z := Complex.ext rfl he
    rw [← he', shiftContinuation_real, ← ofReal_sub, initialAxis_real hin hs hr,
      shift_add, show s + (z.re - s) = z.re by linarith]
  · rw [shiftContinuation, ite_eq_left hp, initialAxis_translate hin hs s hp]

theorem shiftContinuation_cont (v : E) :
    ContinuousOn (fun z => shiftContinuation hin hs z v) edge := by
  intro z hz
  rcases (show 0 ≤ z.im from hz).eq_or_lt with he | hp
  · have he' : (z.re : ℂ) = z := Complex.ext rfl he
    have hlt : z.re - z.re < 1 := by simp
    have hc := initialAxis_translate_cont hin hs z.re z.re hlt v
    conv at hc => arg 3; rw [he']
    refine hc.congr_of_eventuallyEq ?_ (shiftContinuation_chart hin hs z.re hz hlt v)
    have hh : ∀ᶠ w in 𝓝 z, w.re - z.re < 1 :=
      (continuous_re.sub continuous_const).continuousAt.eventually (gt_mem_nhds hlt)
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with w hw hh'
      using shiftContinuation_chart hin hs z.re hw hh' v
  · exact ((shiftContinuation_hol hin hs v).differentiableAt
      (EOW.upperHalfPlane_isOpen.mem_nhds hp)).continuousAt.continuousWithinAt

/-- The positive-energy upper half-plane continuation of the shift. -/
def shiftAxis : TubeAxis E where
  act := shiftContinuation hin hs
  upper x := by
    refine ⟨shiftContinuation_hol hin hs x, shiftContinuation_cont hin hs x, fun z _ => ?_⟩
    rw [shiftContinuation]
    split
    · exact initialAxis_contract hin ‹_› x
    · exact ((shift hin hs z.re).norm_map x).le

theorem shiftAxis_real (t : ℝ) (x : E) :
    (shiftAxis hin hs).act t x = shift hin hs t x :=
  shiftContinuation_real hin hs t x

end UniqueCFT.Modular.Inclusion
end
