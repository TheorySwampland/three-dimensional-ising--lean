module

public import StressTensor.Affine.Edge.Count
public import StressTensor.Affine.Translation.Geometry

/-! Integer low-block widths at a fixed power resolution. The last-cell
merger costs at most a factor of two in the resolution. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open Filter Translation

variable {s l w : ℕ} {M : ℝ}

theorem width_eventually : ∀ᶠ s : ℕ in atTop, 1 ≤ s ∧ ∃ w : ℕ, 0 < w ∧ 6*w ≤ s ∧
    (s:ℝ) * ((s:ℝ)^(-exponent)/2) ≤ w ∧ (w:ℝ) ≤ (s:ℝ)^(-exponent)*s := by
  have h : 0 < exponent := by norm_num [exponent]
  have h' : 0 < -exponent + 1 := by norm_num [exponent]
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop h').eventually (eventually_ge_atTop 2)),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_neg_atTop h).eventually_le_const (by norm_num : (0:ℝ) < 1/6))]
    with s hs h₁ h₂
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [Real.rpow_add hs', Real.rpow_one] at h₁
  let w := ⌊(s:ℝ)^(-exponent)*s⌋₊
  have hw : (w:ℝ) ≤ (s:ℝ)^(-exponent)*s := Nat.floor_le (by positivity)
  have hw' : (s:ℝ)^(-exponent)*s < (w:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨hs, w, ?_, ?_, ?_, hw⟩
  · have hp : (0:ℝ) < w := by linarith
    exact_mod_cast hp
  · have hu : (6:ℝ)*w ≤ s := by linarith [mul_le_mul_of_nonneg_right h₂ hs'.le]
    exact_mod_cast hu
  linarith

theorem card_power (hs : 1 ≤ s) (hM : 1 ≤ M) (hM' : M ≤ (s:ℝ)^exponent)
    (hl : (l:ℝ) ≤ M*s) (hw : (s:ℝ) * ((s:ℝ)^(-exponent)/2) ≤ w) :
    (Fintype.card (Index l w):ℝ) ≤ 8 * (s:ℝ)^(6*exponent) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hm := zero_lt_one.trans_le hM
  have hp : 0 < (s:ℝ)^(-exponent)/2 := by positivity
  refine (card_index_bound hs' hp hl hw).trans ?_
  calc
    _ ≤ ((s:ℝ)^exponent / ((s:ℝ)^(-exponent)/2))^3 := by gcongr
    _ = (2 * (s:ℝ)^(exponent+exponent))^3 := by
      rw [Real.rpow_add hs', Real.rpow_neg hs'.le, div_div_eq_mul_div, div_inv_eq_mul]; ring
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hs'.le]
      norm_num
      ring_nf

end StressTensor.Affine.Edge
end
