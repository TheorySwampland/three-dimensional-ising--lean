module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Logarithmic asymptotics from one discrete dilation. A normalization
comparable to an antitone function need not itself be monotone. Cesàro
averaging measures its slope on one geometric progression, and the
antitone comparison then interpolates between consecutive scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology

/-- The asymptotic slope is the Cesàro mean of successive increments. -/
theorem tendsto_div_nat_of_sub {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 a)) :
    Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 a) := by
  have h := hu.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (u 0))
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_range_sub]
  ring

/-- An eventually bounded additive discrepancy does not affect the
slope with respect to any parameter tending to infinity. -/
theorem tendsto_div_of_bounded_gap {ι : Type*} {l : Filter ι} {u v t : ι → ℝ} {a C : ℝ}
    (hu : Tendsto (fun i => u i / t i) l (𝓝 a)) (ht : Tendsto t l atTop)
    (hgap : ∀ᶠ i in l, |v i - u i| ≤ C) :
    Tendsto (fun i => v i / t i) l (𝓝 a) := by
  have hC := ht.const_div_atTop C
  have hs := hu.sub hC
  have ha := hu.add hC
  rw [sub_zero] at hs
  rw [add_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs ha ?_ ?_
  · filter_upwards [hgap, ht.eventually (eventually_ge_atTop 0)] with i hi hti
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hi).1]) hti
  · filter_upwards [hgap, ht.eventually (eventually_ge_atTop 0)] with i hi hti
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hi).2]) hti

/-- For an antitone profile the integral observations determine the
asymptotic slope at real arguments. -/
theorem tendsto_slope_antitone {g : ℝ → ℝ} {a : ℝ} (hg : Antitone g)
    (hn : Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun t => g t / t) atTop (𝓝 a) := by
  have haux (k : ℝ → ℕ) (hk : Tendsto k atTop atTop)
      (hr : Tendsto (fun t => (k t : ℝ) / t) atTop (𝓝 1)) :
      Tendsto (fun t => g (k t) / t) atTop (𝓝 a) := by
    have h := (hn.comp hk).mul hr
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with t ht
    exact div_mul_div_cancel₀ (by exact_mod_cast ht.ne' : (k t : ℝ) ≠ 0)
  have hu := haux _ tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop
  have hl := haux (fun t => ⌊t⌋₊ + 1)
    ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop) (by
      simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using
        (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply div_le_div_of_nonneg_right _ ht
    apply hg
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (hg (Nat.floor_le ht)) ht

/-- A ratio for a single change of units determines the logarithmic
slope of any positive antitone function comparable to the square of
those units at reciprocal arguments. -/
theorem tendsto_log_slope_of_comparison {q z : ℝ → ℝ} {Δ C : ℝ}
    (hq : ∀ r, 0 < q r) (hm : Antitone q) (hC : 0 < C)
    (hc : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < z a ∧
      q (1 / a) ≤ C * z a ^ 2 ∧ z a ^ 2 ≤ C * q (1 / a))
    (hz : Tendsto (fun a => z (Real.exp (-1) * a) / z a) (𝓝[>] 0)
      (𝓝 (Real.exp (-1) ^ Δ))) :
    Tendsto (fun r => Real.log (q r) / Real.log r) atTop (𝓝 (-2 * Δ)) := by
  let b : ℕ → ℝ := fun n => (Real.exp n)⁻¹
  have hb : Tendsto b atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  let u (n : ℕ) := 2 * Real.log (z (b n))
  let g (t : ℝ) := Real.log (q (Real.exp t))
  have hu : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 (-2 * Δ)) := by
    have h := ((hz.comp hb).log (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne').const_mul 2
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp, show 2 * (Δ * -1) = -2 * Δ by ring] at h
    refine h.congr' ?_
    filter_upwards [hb.eventually hc, (hb.comp (tendsto_add_atTop_nat 1)).eventually hc]
      with n hn hs
    have he : Real.exp (-1) * b n = b (n + 1) := by
      simp only [b, Nat.cast_add, Nat.cast_one, Real.exp_add, Real.exp_neg, mul_inv_rev]
    change 2 * Real.log (z (Real.exp (-1) * b n) / z (b n)) = _
    rw [he, Real.log_div (show 0 < z (b (n + 1)) from hs.1).ne' hn.1.ne', mul_sub]
  have hgap : ∀ᶠ n : ℕ in atTop, |g n - u n| ≤ Real.log C := by
    filter_upwards [hb.eventually hc] with n hn
    obtain ⟨hp, h₁, h₂⟩ := hn
    have hl := Real.log_le_log (hq _) h₁
    have hr := Real.log_le_log (pow_pos hp 2) h₂
    rw [Real.log_mul hC.ne' (pow_pos hp 2).ne', Real.log_pow] at hl
    rw [Real.log_mul hC.ne' (hq _).ne', Real.log_pow] at hr
    have he : 1 / b n = Real.exp n := by simp [b]
    rw [he] at hl hr
    push_cast at hl hr
    unfold g u
    exact abs_le.mpr ⟨by linarith only [hr], by linarith only [hl]⟩
  have hg : Antitone g :=
    fun _ _ h => Real.log_le_log (hq _) (hm (Real.exp_le_exp.mpr h))
  have hh := tendsto_slope_antitone hg (tendsto_div_of_bounded_gap
    (tendsto_div_nat_of_sub hu) tendsto_natCast_atTop_atTop hgap)
  refine (hh.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp only [Function.comp_apply, g, Real.exp_log hr]

/-- Fixed positive changes in radius do not change the logarithmic slope. -/
theorem tendsto_log_slope_mul {q : ℝ → ℝ} {a c : ℝ}
    (h : Tendsto (fun r => Real.log (q r) / Real.log r) atTop (𝓝 a)) (hc : 0 < c) :
    Tendsto (fun r => Real.log (q (c * r)) / Real.log r) atTop (𝓝 a) := by
  have ht : Tendsto (fun r => c * r) atTop atTop := tendsto_id.const_mul_atTop hc
  have hl : Tendsto (fun r => Real.log (c * r) / Real.log r) atTop (𝓝 1) := by
    have h₀ := (Real.tendsto_log_atTop.const_div_atTop (Real.log c)).add_const 1
    rw [zero_add] at h₀
    refine h₀.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    rw [Real.log_mul hc.ne' (zero_lt_one.trans hr).ne', add_div,
      div_self (Real.log_pos hr).ne']
  have hy := (h.comp ht).mul hl
  rw [mul_one] at hy
  refine hy.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with r hr
  exact div_mul_div_cancel₀ (Real.log_pos hr).ne'

end UniqueCFT
end
