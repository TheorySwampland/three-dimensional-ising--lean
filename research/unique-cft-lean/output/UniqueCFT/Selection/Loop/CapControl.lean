module

public import UniqueCFT.Selection.Inner.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The error of a sharp angular cutoff is controlled by the same cap
weight as the transport estimate. A difference of retained weights
controls that cap even when no positive term was reserved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real Set Entropy.Sweep.Inner

variable {p ε δ θ c d β : ℝ}

theorem cap_comparison (hp : 0 < p) (hp' : p ≤ 1)
    (he : 0 < ε) (hed : ε ≤ δ) (ht : 0 < θ)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hd : c ≤ d) (hd' : d ≤ 1) :
    capWeight p ε θ ≤
      2 * (retainedCut p ε c θ - retainedCut p δ d θ) +
      4 * (ε/δ)^p * retainedCut p ε c θ := by
  have hδ := he.trans_le hed
  have hq := rpow_nonneg (div_pos he hδ).le p
  have hl := (retainedCut_sandwich hp.le he ht.le hc).1
  have hu := ((retainedCut_sandwich hp.le hδ ht.le (hc.trans hd)).2).trans
    (show powerCut p δ θ ≤ (θ/δ)^p from min_le_left _ _)
  have hm := retainedCut_mono hp he hed ht.le hc hd hd'
  rcases le_total θ ε with hx | hx
  · have hx' := rpow_le_one (div_pos ht he).le ((div_le_one he).mpr hx) hp.le
    rw [powerCut, min_eq_left hx'] at hl
    have h₁ : (θ/ε)^p ≤ 2 * retainedCut p ε c θ := by
      linarith only [hl, mul_le_mul_of_nonneg_right hc' (rpow_nonneg (div_pos ht he).le p)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hq
    rw [← mul_rpow (div_pos he hδ).le (div_pos ht he).le,
      show ε/δ*(θ/ε) = θ/δ by field_simp] at h₂
    apply (min_le_left _ _).trans
    linarith only [h₁,h₂,hu]
  have hw := capWeight.nonneg p he ht
  have hw' := (div_le_one ht).mpr hx
  have hw₁ : capWeight p ε θ ≤ 1 := (min_le_right _ _).trans hw'
  have hw₂ : capWeight p ε θ ≤ (ε/θ)^p := by
    refine (min_le_right _ _).trans ?_
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge (div_pos he ht) hw' hp'
  have hv := mul_le_mul hw₂ hu
    (retainedCut_bounds hp.le hδ ht.le (hc.trans hd) hd').1
    (rpow_nonneg (div_pos he ht).le p)
  rw [← mul_rpow (div_pos he ht).le (div_pos ht hδ).le,
    show ε/θ*(θ/δ) = ε/δ by field_simp] at hv
  rw [powerCut, min_eq_right (one_le_rpow ((one_le_div he).mpr hx) hp.le), mul_one] at hl
  have hh : 1/2 ≤ retainedCut p ε c θ := by linarith only [hc',hl]
  linarith only [mul_le_mul_of_nonneg_left hh hw, hv,
    mul_le_mul_of_nonneg_right hw₁ (sub_nonneg.mpr hm), mul_le_mul_of_nonneg_left hh hq]

theorem sharp_comparison (hp : 0 < p) (hp' : p ≤ 1) (he : 0 < ε)
    (hb : β ∈ Icc (ε/4) (ε/3)) (ht : 0 < θ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |(if β/2 < θ then 1 else 0) - retainedCut p ε c θ| ≤ 8 * capWeight p ε θ := by
  have hh := retainedCut_bounds hp.le he ht.le hc hc'
  rcases le_total θ ε with hx | hx
  · have hu := rpow_le_one (div_pos ht he).le ((div_le_one he).mpr hx) hp.le
    rw [capWeight, min_eq_left (hu.trans ((one_le_div ht).mpr hx))]
    split
    · next h =>
        rw [abs_of_nonneg (sub_nonneg.mpr hh.2)]
        have hl : 1/8 ≤ θ/ε := (le_div_iff₀ he).mpr (by linarith only [h,hb.1])
        have hv := rpow_le_rpow_of_exponent_ge (div_pos ht he) ((div_le_one he).mpr hx) hp'
        rw [rpow_one] at hv
        linarith only [hl,hv,hh.1]
    rw [zero_sub, abs_neg, abs_of_nonneg hh.1]
    have hl := (retainedCut_sandwich hp.le he ht.le hc).2.trans
      (show powerCut p ε θ ≤ (θ/ε)^p from min_le_left _ _)
    linarith only [hl,hh.1]
  have hu := one_le_rpow ((one_le_div he).mpr hx) hp.le
  rw [ite_eq_left (by linarith only [hb.2,hx,he] : β/2 < θ),
    abs_of_nonneg (sub_nonneg.mpr hh.2), retainedCut_large hp.le he hx,
    sub_sub_cancel, capWeight, min_eq_right (((div_le_one ht).mpr hx).trans hu)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hc']) (div_pos he ht).le

end UniqueCFT.Selection.Loop
end
