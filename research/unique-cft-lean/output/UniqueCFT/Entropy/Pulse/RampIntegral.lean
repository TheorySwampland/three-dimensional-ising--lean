module

public import UniqueCFT.Entropy.Pulse.RampBound
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated error at the top of a finite stack

The two transition regions have width at most three meshes each. Their
heights may stay bounded away from zero and their Lipschitz constants
may diverge. Only their integrated errors are needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer.Ramp

open Set MeasureTheory

private def pane (a b c : ℝ) := (Icc a b).indicator (fun _ => c)

private theorem pane_integrable (a b c : ℝ) : Integrable (pane a b c) :=
  (integrableOn_const (C := c) (by simp : volume (Icc a b) ≠ ⊤)).integrable_indicator
    measurableSet_Icc

private theorem pane_integral {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ x, pane a b c x) = (b-a)*c := by
  rw [pane,integral_indicator_const _ measurableSet_Icc, Measure.real_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private theorem pane_nonneg {a b c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ pane a b c x :=
  indicator_nonneg (fun _ _ => hc) _

namespace Data

variable {L u v c M β : ℝ} {f : ℝ → ℝ} {n : ℕ} (d : Data L u v c M f)

include d

theorem error (hβ : 0 < β) (hl : β ≤ u) (hr : β ≤ L-v)
    (hn : M ≤ n*β) :
    (∫ x, |f x - level u v c M β f n x|) ≤ β * (L/2 + 6*M) := by
  let E := fun x => |f x - level u v c M β f n x|
  have hc : Continuous E := (d.lip.continuous.sub
    (level_lip d.lip u v c M β n).continuous).abs
  have hs : HasCompactSupport E := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := L))
    intro x hx
    exact by_contra fun he => hx (by simp [E,d.support hβ hl hr n he])
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hs
  let B := pane 0 L (β/2)
  let A := pane (u-β) (u+2*β) M
  let C := pane (v-2*β) (v+β) M
  have he (x : ℝ) : E x ≤ B x + (A x + C x) := by
    have hb : 0 ≤ B x := pane_nonneg (half_pos hβ).le _
    have ha : 0 ≤ A x := pane_nonneg d.pos.le _
    have hq : 0 ≤ C x := pane_nonneg d.pos.le _
    by_cases hx : x ∈ Icc 0 L
    · have hb' : B x = β/2 := indicator_of_mem hx _
      rw [hb']
      by_cases hy : x ∈ Icc (u-β) (u+2*β)
      · have hh : A x = M := indicator_of_mem hy _
        rw [hh]
        exact (d.global_error hβ n x).trans (add_le_add le_rfl (le_add_of_nonneg_right hq))
      by_cases hz : x ∈ Icc (v-2*β) (v+β)
      · have hh : C x = M := indicator_of_mem hz _
        rw [hh]
        exact (d.global_error hβ n x).trans (add_le_add le_rfl (le_add_of_nonneg_left ha))
      exact (d.interior_error hβ hn hy hz).trans (le_add_of_nonneg_right (add_nonneg ha hq))
    · have hz : E x = 0 := by simp [E,d.support hβ hl hr n hx]
      rw [hz]
      exact add_nonneg hb (add_nonneg ha hq)
  have hiB : Integrable B := pane_integrable _ _ _
  have hiA : Integrable A := pane_integrable _ _ _
  have hiC : Integrable C := pane_integrable _ _ _
  refine (integral_mono hi (hiB.add (hiA.add hiC)) he).trans_eq ?_
  rw [integral_add' hiB (hiA.add hiC), integral_add' hiA hiC]
  unfold B A C
  rw [pane_integral (d.left.le.trans (d.middle.trans d.right.le)),
    pane_integral (by linarith only [hβ] : u-β ≤ u+2*β),
    pane_integral (by linarith only [hβ] : v-2*β ≤ v+β)]
  ring

end Data
end UniqueCFT.Geometry.Pulse.Layer.Ramp
end
