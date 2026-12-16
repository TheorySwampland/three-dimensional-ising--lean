module

public import UniqueCFT.Geometry.Pulse.StepContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The bend has the sharp Lipschitz bound on the entire real line. On a
single period the estimate is a comparison of truncated ramps. Across
periods the two partial steps and every intervening full step have the
same bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology


variable {h τ k x y a : ℝ}


theorem localRise_sub (hh : 0 < h) (hτ' : τ < 1/4) (hxy : x ≤ y) :
    0 ≤ localRise h τ y - localRise h τ x ∧ localRise h τ y - localRise h τ x ≤ y - x := by
  have ht := mul_le_mul_of_nonneg_right (by linarith : τ ≤ 1 - τ) hh.le
  have hf (a : ℝ) : 0 ≤ max 0 (y - a) - max 0 (x - a) ∧
      max 0 (y - a) - max 0 (x - a) ≤ y - x := by
    refine ⟨sub_nonneg.mpr (max_le_max le_rfl (by linarith)), ?_⟩
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (0 : ℝ) (x - a)])
      (by linarith [le_max_right (0 : ℝ) (x - a)])
  unfold localRise
  constructor
  · rcases le_total y ((1 - τ) * h) with hy | hy
    · rw [max_eq_left (sub_nonpos.mpr hy), max_eq_left (sub_nonpos.mpr (hxy.trans hy)),
        sub_zero, sub_zero]
      exact (hf _).1
    rw [max_eq_right (sub_nonneg.mpr hy), max_eq_right (sub_nonneg.mpr (ht.trans hy))]
    rw [sub_nonneg, sub_le_iff_le_add]
    exact max_le (by linarith only [ht, le_max_left (0 : ℝ) (x - (1 - τ) * h)])
      (by linarith only [le_max_right (0 : ℝ) (x - (1 - τ) * h)])
  · linarith only [(hf (τ * h)).2, (hf ((1 - τ) * h)).1]

private theorem localRise_end (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    localRise h τ h = (1 - 2 * τ) * h := by
  apply (div_eq_iff hh.ne').mp
  rw [← localRise_scale hh, div_self hh.ne', rise_end hτ.le (by linarith)]

private theorem localRise_start (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    localRise h τ 0 = 0 := by
  have he := localRise_scale hh τ 0
  rw [zero_div, rise_start hτ.le (by linarith)] at he
  exact ((div_eq_iff hh.ne').mp he.symm).trans (zero_mul h)

theorem bend_unit_sub (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) (hxy : x ≤ y) :
    0 ≤ bend h τ 1 y - bend h τ 1 x ∧ bend h τ 1 y - bend h τ 1 x ≤ y - x := by
  obtain ⟨m, u, hu, hu', rfl⟩ := decompose hh x
  obtain ⟨n, v, hv, hv', rfl⟩ := decompose hh y
  rw [bend_frame 1 m hh hτ hτ' hu hu'.le, bend_frame 1 n hh hτ hτ' hv hv'.le]
  simp only [mean, one_mul, mul_one]
  have hmn : m ≤ n := by
    by_contra! h
    have he : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    linarith only [mul_le_mul_of_nonneg_right he hh.le, hu, hv', hxy]
  rcases hmn.eq_or_lt with rfl | hmn
  · have hz : u ≤ v := by linarith
    constructor <;> linarith only [(localRise_sub hh hτ' hz).1, (localRise_sub hh hτ' hz).2]
  have he : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
  have hgap : 0 ≤ (n : ℝ) * h - (m : ℝ) * h - h := by
    linarith only [mul_le_mul_of_nonneg_right he hh.le]
  have hp := localRise_sub hh hτ' hu'.le
  have hq := localRise_sub hh hτ' hv
  rw [localRise_end hh hτ hτ'] at hp
  rw [localRise_start hh hτ hτ'] at hq
  constructor
  · linarith only [hp.1, hq.1, mul_nonneg (by linarith : 0 ≤ 1 - 2 * τ) hgap]
  · linarith only [hp.2, hq.2, mul_nonneg hτ.le hgap]

theorem bend_unit (h τ k x : ℝ) : bend h τ k x = k * bend h τ 1 x := by
  unfold bend mean
  ring

theorem bend_sub_le (k x y : ℝ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    |bend h τ k x - bend h τ k y| ≤ |k| * |x - y| := by
  rw [bend_unit h τ k x, bend_unit h τ k y, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total y x with hxy | hxy
  · obtain ⟨hl, hu⟩ := bend_unit_sub hh hτ hτ' hxy
    rwa [abs_of_nonneg hl, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · obtain ⟨hl, hu⟩ := bend_unit_sub hh hτ hτ' hxy
    rwa [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg hl, abs_of_nonneg (sub_nonneg.mpr hxy)]

theorem abs_bend_le (k a : ℝ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    |bend h τ k a| ≤ |k| * |a| := by
  have hz : bend h τ k 0 = 0 := by simpa using (bend_end k 0 hh hτ hτ')
  simpa only [hz, sub_zero] using bend_sub_le k a 0 hh hτ hτ'


end UniqueCFT.Geometry.Pulse
end
