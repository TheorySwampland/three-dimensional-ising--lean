module

public import UniqueCFT.Analysis.Rigidity.Velocity.RateBlend
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare rates only on packets with opposite projections through a
fixed cut. The cost is zero for a common rate on that cut, regardless
of how many packets pass through it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset

variable {ι : Type*} [Fintype ι] {g r t : ι → ℝ} {ε C : ℝ} {u : ℝ → ℝ}

def opposed (g t : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, max (g i) 0 * max (-(g j)) 0 * max (t i - t j) 0) /
    ∑ i, max (g i) 0

theorem opposed_nonneg (g t : ι → ℝ) : 0 ≤ opposed g t :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    (sum_nonneg fun _ _ => le_max_right _ _)

private theorem pair_balance (p n r : ι → ℝ) :
    (∑ i, ∑ j, p i * n j * (r j - r i)) =
      (∑ i, p i) * (∑ j, n j*(r j-1)) - (∑ i, p i*(r i-1))*(∑ j, n j) := by
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

private theorem gap_add (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with ha|ha
  · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha),sub_zero]
  rw [max_eq_right ha,max_eq_left (neg_nonneg.mpr ha),zero_sub,neg_neg]

theorem opposed_estimate (hg : 0 ≤ ∑ i, g i) (he : 0 ≤ ε) (hr : ∀ i, 0 < g i → 1 ≤ r i)
    (hd : ∀ i j, 0 < g i → g j < 0 → r j - r i ≤ ε * max (t i - t j) 0) :
    (∑ i, g i) ≤ (∑ i, r i * g i) + ε * opposed g t := by
  let p := fun i => max (g i) 0
  let n := fun i => max (-(g i)) 0
  have hp (i) : 0 ≤ p i := le_max_right _ _
  have hn (i) : 0 ≤ n i := le_max_right _ _
  have hx : (∑ i, g i) = (∑ i, p i) - ∑ i, n i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (gap_add _).symm
  have hy : (∑ i, g i) - (∑ i, r i * g i) =
      (∑ i, n i * (r i-1)) - ∑ i, p i * (r i-1) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi : p i - n i = g i := gap_add _
    rw [← hi]
    ring
  have hnp : (∑ i, n i) ≤ ∑ i, p i := sub_nonneg.mp (hx ▸ hg)
  rcases (sum_nonneg (s := univ) fun i _ => hp i).eq_or_lt with h|h
  · have hz : (∑ i, n i) = 0 := (hnp.trans_eq h.symm).antisymm
      (sum_nonneg fun i _ => hn i)
    have hv (i) : g i = 0 := by
      rw [← gap_add (g i)]
      change p i - n i = 0
      rw [(sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h.symm i (mem_univ i),
        (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz i (mem_univ i),sub_zero]
    simpa only [hv,mul_zero,sum_const_zero,zero_add] using
      (mul_nonneg he (opposed_nonneg g t))
  rw [← sub_le_iff_le_add',hy,opposed,←mul_div_assoc,le_div_iff₀ h]
  refine le_trans (b := ∑ i, ∑ j, p i * n j * (r j-r i)) ?_ ?_
  · rw [pair_balance]
    have hv (i) : 0 ≤ p i * (r i - 1) := by
      rcases le_or_gt (g i) 0 with hi|hi
      · simp [p,max_eq_right hi]
      exact mul_nonneg (hp i) (sub_nonneg.mpr (hr i hi))
    linarith only [mul_le_mul_of_nonneg_left hnp (sum_nonneg (s := univ) fun i _ => hv i)]
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  change p i * n j * (r j - r i) ≤ ε * (p i * n j * max (t i - t j) 0)
  by_cases hi : 0 < g i
  · by_cases hj : g j < 0
    · rw [mul_left_comm ε]
      exact mul_le_mul_of_nonneg_left (hd i j hi hj) (mul_nonneg (hp i) (hn j))
    simp only [n,max_eq_right (neg_nonpos.mpr (not_lt.mp hj)),mul_zero,zero_mul,le_refl]
  simp only [p,max_eq_right (not_lt.mp hi),zero_mul,mul_zero,le_refl]

theorem opposed_rate (h : Blend u C ε) (he : 0 ≤ ε) (t : ι → ℝ) (hg : 0 ≤ ∑ i, g i) :
    (∑ i, g i) ≤ (∑ i, u (t i) * g i) + ε * opposed g t := by
  refine opposed_estimate hg he (fun _ _ => (h.bounds _).1) ?_
  intro i j _ _
  rcases le_total (t j) (t i) with ht|ht
  · rw [max_eq_left (sub_nonneg.mpr ht)]
    exact h.drop _ _ ht
  exact (sub_nonpos.mpr (h.anti ht)).trans (mul_nonneg he (le_max_right _ _))

theorem opposed_log (t : ι → ℝ) (hg : 0 ≤ ∑ i, g i) {T : ℝ}
    (ht : ∀ i, 0 < g i → t i ≤ T) :
    (∑ i, t i * g i) ≤ T * (∑ i, g i) + opposed g t := by
  have h := opposed_estimate (r := fun i => 1 + (T - t i)) (t := t) hg zero_le_one
    (fun i hi => le_add_of_nonneg_right (sub_nonneg.mpr (ht i hi)))
    (fun i j _ _ => by rw [one_mul,add_sub_add_left_eq_sub,sub_sub_sub_cancel_left]
                       exact le_max_left _ _)
  simp only [add_mul,sub_mul,one_mul,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  linarith only [h]

end UniqueCFT.Rigidity.Velocity.Circuit
end
