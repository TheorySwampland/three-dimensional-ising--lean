module

public import UniqueCFT.Selection.PotentialCap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The retained angular weight after reserving a multiple of the
transport error. The aperture can move, and the reserved coefficient
may vary monotonically with it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Selection Real

/-- Soft power cutoff at angle ε. -/
def powerCut (p ε θ : ℝ) := min ((θ / ε) ^ p) 1

/-- Soft power cutoff with c times the small-angle error reserved. -/
def retainedCut (p ε c θ : ℝ) := powerCut p ε θ - c * capWeight p ε θ

variable {p ε η c d θ : ℝ}

theorem measurable_retainedCut (p ε c : ℝ) : Measurable (retainedCut p ε c) := by
  have hm : Measurable (fun θ : ℝ => (θ / ε) ^ p) :=
    (measurable_id.div_const ε).pow_const _
  exact (hm.min measurable_const).sub
    ((hm.min (measurable_const.div measurable_id)).const_mul c)

theorem powerCut_nonneg (p : ℝ) (hε : 0 < ε) (hθ : 0 ≤ θ) : 0 ≤ powerCut p ε θ :=
  le_min (Real.rpow_nonneg (div_nonneg hθ hε.le) _) zero_le_one

theorem retainedCut_small (hp : 0 ≤ p) (hε : 0 < ε) (hθ : 0 < θ) (hle : θ ≤ ε) (c : ℝ) :
    retainedCut p ε c θ = (1-c) * (θ / ε) ^ p := by
  have h := rpow_le_one (div_pos hθ hε).le ((div_le_one hε).mpr hle) hp
  rw [retainedCut, powerCut, capWeight, min_eq_left h,
    min_eq_left (h.trans ((one_le_div hθ).mpr hle)), sub_mul, one_mul]

theorem retainedCut_large (hp : 0 ≤ p) (hε : 0 < ε) (hle : ε ≤ θ) (c : ℝ) :
    retainedCut p ε c θ = 1 - c * (ε / θ) := by
  have h := one_le_rpow ((one_le_div hε).mpr hle) hp
  rw [retainedCut, powerCut, capWeight, min_eq_right h,
    min_eq_right (((div_le_one (hε.trans_le hle)).mpr hle).trans h)]

theorem retainedCut_sandwich (hp : 0 ≤ p) (hε : 0 < ε) (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    (1-c) * powerCut p ε θ ≤ retainedCut p ε c θ ∧ retainedCut p ε c θ ≤ powerCut p ε θ := by
  have hn : 0 ≤ capWeight p ε θ :=
    le_min (rpow_nonneg (div_nonneg hθ hε.le) _) (div_nonneg hε.le hθ)
  have hl : capWeight p ε θ ≤ powerCut p ε θ := by
    refine le_min (min_le_left _ _) ?_
    rcases le_total θ ε with h | h
    · exact (min_le_left _ _).trans
        (rpow_le_one (div_nonneg hθ hε.le) ((div_le_one hε).mpr h) hp)
    · exact (min_le_right _ _).trans ((div_le_one (hε.trans_le h)).mpr h)
  rw [retainedCut, sub_mul, one_mul]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hl hc) _,
    sub_le_self _ (mul_nonneg hc hn)⟩

theorem retainedCut_bounds (hp : 0 ≤ p) (hε : 0 < ε) (hθ : 0 ≤ θ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) : 0 ≤ retainedCut p ε c θ ∧ retainedCut p ε c θ ≤ 1 :=
  let h := retainedCut_sandwich hp hε hθ hc
  ⟨(mul_nonneg (sub_nonneg.mpr hc') (powerCut_nonneg p hε hθ)).trans h.1,
    h.2.trans (min_le_right _ _)⟩

/-- The retained portion increases as the aperture shrinks. -/
theorem retainedCut_mono (hp : 0 < p) (hε : 0 < ε) (hη : ε ≤ η) (hθ : 0 ≤ θ)
    (hc : 0 ≤ c) (hd : c ≤ d) (hd' : d ≤ 1) :
    retainedCut p η d θ ≤ retainedCut p ε c θ := by
  have hη' := hε.trans_le hη
  rcases hθ.eq_or_lt with h | h
  · subst θ
    simp [retainedCut, powerCut, capWeight, Real.zero_rpow hp.ne']
  rcases le_total θ ε with hl | hl
  · rw [retainedCut_small hp.le hη' h (hl.trans hη), retainedCut_small hp.le hε h hl]
    exact mul_le_mul (sub_le_sub_left hd _)
      (rpow_le_rpow (div_pos h hη').le (div_le_div_of_nonneg_left h.le hε hη) hp.le)
      (rpow_nonneg (div_pos h hη').le _) (sub_nonneg.mpr (hd.trans hd'))
  rw [retainedCut_large hp.le hε hl]
  rcases le_total η θ with hu | hu
  · rw [retainedCut_large hp.le hη' hu]
    exact sub_le_sub_left (mul_le_mul hd (div_le_div_of_nonneg_right hη h.le)
      (div_pos hε h).le (hc.trans hd)) _
  rw [retainedCut_small hp.le hη' h hu]
  have ht := mul_le_of_le_one_right (sub_nonneg.mpr hd')
    (rpow_le_one (div_pos h hη').le ((div_le_one hη').mpr hu) hp.le)
  exact ht.trans (sub_le_sub_left
    ((mul_le_of_le_one_right hc ((div_le_one h).mpr hl)).trans hd) _)

end UniqueCFT.Entropy.Sweep.Inner
end
