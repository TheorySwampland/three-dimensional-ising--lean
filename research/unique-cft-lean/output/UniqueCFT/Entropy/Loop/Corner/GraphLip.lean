module

public import UniqueCFT.Entropy.Loop.Corner.GraphSupport
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Linarith

/-! The bisector coordinates keep every normal within a quarter turn.
Consequently the inverse of the vertical parameter map preserves
Lebesgue null sets, including at a sharp vertex. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set MeasureTheory

variable {s β : ℝ}

private theorem normal_sin_le (hb : β ∈ Ioo 0 (π/2)) {α : ℝ}
    (ha : α ∈ Icc (-(β/2)) (β/2)) : |sin α| ≤ cos α := by
  have hα := abs_le.mpr ha
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith only [hα,hb.2,pi_pos]), ← cos_abs α,
    ← sin_pi_div_two_sub]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [abs_nonneg α,pi_pos])
    (by linarith only [abs_nonneg α]) (by linarith only [hα,hb.2])

theorem profile_difference (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (x y : ℝ) :
    profile s β x - profile s β y ≤ |x-y| := by
  obtain ⟨α,ha,he⟩ := profile_contact hs hb y
  have hc := (half_cos_pos hb).trans_le (normal_cos hb ha)
  apply le_of_mul_le_mul_left _ hc
  have hh := profile_support hs hb ha x
  have hu : sin α * (y-x) ≤ cos α * |x-y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm y]
    exact mul_le_mul_of_nonneg_right (normal_sin_le hb ha) (abs_nonneg (x-y))
  linarith only [hh,he,hu]

theorem profile_lipschitz (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    LipschitzWith 1 (profile s β) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  exact abs_sub_le_iff.mpr ⟨profile_difference hs hb x y,
    (profile_difference hs hb y x).trans_eq (abs_sub_comm y x)⟩

def inverseDepth (s β v : ℝ) := s - cos (β/2)*profile s β v + sin (β/2)*v

theorem inverseDepth_lipschitz (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    LipschitzWith 2 (inverseDepth s β) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hp := (profile_lipschitz hs hb).dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hp
  have hu : |cos (β/2)*(profile s β y - profile s β x)| ≤ |x-y| := by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hp
  have hv : |sin (β/2)*(x-y)| ≤ |x-y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_ofNat,two_mul]
  rw [show inverseDepth s β x - inverseDepth s β y =
    cos (β/2)*(profile s β y - profile s β x) + sin (β/2)*(x-y) by
      unfold inverseDepth
      linarith]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

theorem inverseDepth_null (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) {A : Set ℝ}
    (hA : volume A = 0) : volume (inverseDepth s β '' A) = 0 := by
  have hh := (inverseDepth_lipschitz hs hb).hausdorffMeasure_image_le zero_le_one A
  rw [hausdorffMeasure_real,hA,mul_zero] at hh
  exact nonpos_iff_eq_zero.mp hh

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
