module

public import UniqueCFT.Analysis.Repair.Parameter
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-dimensional changes of radius on the auxiliary interval.
Both orientations are allowed. The physical integration intervals are
contained in the images uniformly in the perturbation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairRadius

open MeasureTheory Set
open scoped ENNReal

private def fraction (a b x : ℝ) := x / (a*x+b)

private theorem fraction_estimate {a b l u C : ℝ} (hb : b ≠ 0)
    (hd : ∀ x ∈ Icc (2:ℝ) 4, 0 < a*x+b ∧ |b| ≤ C*(a*x+b)^2)
    (hi : (fraction a b 2 ≤ l ∧ u ≤ fraction a b 4) ∨
      (fraction a b 4 ≤ l ∧ u ≤ fraction a b 2)) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Icc l u, f y) ≤
      ENNReal.ofReal C * ∫⁻ x in Icc (2:ℝ) 4, f (fraction a b x) := by
  have hf (x) (hx : x ∈ Icc (2:ℝ) 4) :
      HasDerivAt (fraction a b) (b/(a*x+b)^2) x := by
    have he : HasDerivAt (fun t => a*t+b) a x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).add_const b
    have h := (hasDerivAt_id' x).fun_div he (hd x hx).1.ne'
    rw [one_mul,show a*x+b-x*a = b by ring] at h
    exact h
  have hc : ContinuousOn (fraction a b) (Icc (2:ℝ) 4) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hs : Icc l u ⊆ fraction a b '' Icc (2:ℝ) 4 := by
    rcases hi with h|h
    · exact (Icc_subset_Icc h.1 h.2).trans (intermediate_value_Icc (by norm_num) hc)
    exact (Icc_subset_Icc h.1 h.2).trans (intermediate_value_Icc' (by norm_num) hc)
  have hj : InjOn (fraction a b) (Icc (2:ℝ) 4) := by
    intro x hx y hy he
    have ht := (div_eq_div_iff (hd x hx).1.ne' (hd y hy).1.ne').mp he
    exact mul_right_cancel₀ hb (by linarith only [ht] : x*b = y*b)
  apply (lintegral_mono_set hs).trans
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun x hx => (hf x hx).hasDerivWithinAt) hj f,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc (fun x hx =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [abs_div,abs_of_nonneg (sq_nonneg (a*x+b)),div_le_iff₀ (pow_pos (hd x hx).1 2)]
  exact (hd x hx).2

theorem small_pullback (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Icc (11/12:ℝ) (13/12), f s) ≤ ∫⁻ r in Icc (2:ℝ) 4, f (small r) := by
  have he : small = fraction (2/3) 1 := by
    funext r
    rw [small,fraction,show 1+2*r/3 = 2/3*r+1 by ring]
  rw [he,← one_mul (∫⁻ r in Icc (2:ℝ) 4, f (fraction (2/3) 1 r)),← ENNReal.ofReal_one]
  refine fraction_estimate (by norm_num) ?_ (Or.inl (by norm_num [fraction])) f
  intro x hx
  have ht : 1 ≤ 2/3*x+1 := by linarith only [hx.1]
  rw [abs_one,one_mul]
  exact ⟨zero_lt_one.trans_le ht,one_le_pow₀ ht⟩

theorem outer_pullback {δ r : ℝ} (hδ : δ ∈ Icc 0 (1/10000))
    (hr : r ∈ Icc (2:ℝ) 4) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Icc (23/8:ℝ) (25/8), f x) ≤
      32 * ∫⁻ R in Icc (2:ℝ) 4, f (outer δ R r) := by
  let k := 2/3 * (1+r/3) * δ
  let a := 2/3-k
  let b := -(1+r*k)
  have hr₀ : 0 ≤ r := by linarith only [hr.1]
  have hk : k ∈ Icc (0:ℝ) (1/1000) := by
    unfold k
    refine ⟨mul_nonneg (by positivity) hδ.1,?_⟩
    exact (mul_le_mul (show 2/3*(1+r/3) ≤ 2 by linarith only [hr.2]) hδ.2 hδ.1
      zero_le_two).trans (by norm_num)
  have hkr : r*k ∈ Icc (0:ℝ) (4/1000) :=
    ⟨mul_nonneg hr₀ hk.1,(mul_le_mul hr.2 hk.2 hk.1 (by norm_num)).trans (by norm_num)⟩
  have hb : b < 0 := by unfold b; linarith only [hkr.1]
  have hd (x) (hx : x ∈ Icc (2:ℝ) 4) : 1/4 ≤ a*x+b := by
    have ht := mul_le_mul hx.2 hk.2 hk.1 (by norm_num)
    unfold a b
    linarith only [ht,hx.1,hkr.2]
  have he (R : ℝ) : outer δ R r = fraction a b R := by
    rw [outer,fraction]
    congr 1
    unfold a b k
    ring
  simp_rw [he]
  rw [← show ENNReal.ofReal 32 = 32 by norm_num]
  refine fraction_estimate hb.ne ?_ (Or.inr ⟨?_,?_⟩) f
  · intro x hx
    have ht := hd x hx
    refine ⟨by linarith only [ht],?_⟩
    rw [abs_of_neg hb]
    have hb' : -b ≤ 2 := by unfold b; linarith only [hkr.2]
    linarith only [hb',pow_le_pow_left₀ (by norm_num) ht 2]
  · rw [fraction,div_le_iff₀ ((by norm_num : (0:ℝ)<1/4).trans_le (hd 4 (by norm_num)))]
    unfold a b
    linarith only [hk.2,hkr.2]
  rw [fraction,le_div_iff₀ ((by norm_num : (0:ℝ)<1/4).trans_le (hd 2 (by norm_num)))]
  unfold a b
  linarith only [hk.1,hkr.1]

end UniqueCFT.Geometry.RepairRadius
end
