module

public import StressTensor.Unit.Exterior

/-! Quantitative conversion of the finite-window estimate to the
power-width choice. The two nearest odd integers are rounded separately,
and the two cutoffs are formed at their own macroscopic radii. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter StressTensor.Unit
open scoped Topology

variable {l ω δ η κ τ R S s t h : ℝ}

theorem width_mono (hl : l ≤ 1) (hR : 0 < R) (hrs : R ≤ S) :
    width l R ≤ width l S := by
  unfold width oddWidth
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.floor_mono
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hR.le hrs (sub_nonneg.mpr hl))
      (by norm_num : (0 : ℝ) ≤ 2)))) 1

/-- The same two-sided bound works simultaneously for every S in [R,2R]. -/
theorem width_bounds (hl : 0 < l) (hl' : l < 1) :
    ∀ᶠ R : ℝ in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      (1/2:ℝ) * R ^ (1-l) ≤ width l R ∧ width l R ≤ width l S ∧
      width l S ≤ 3 * width l R ∧ width l S ≤ 3 * R ^ (1-l) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hl')).eventually (eventually_ge_atTop 4)]
    with R hR hb S hrs hs
  have hS := hR.trans_le hrs
  have h₁ := (abs_le.mp (oddWidth_distance (Real.rpow_nonneg hR.le (1-l)))).1
  have h₂ := (abs_le.mp (oddWidth_distance (Real.rpow_nonneg hS.le (1-l)))).2
  change -1 ≤ width l R - R ^ (1-l) at h₁
  change width l S - S ^ (1-l) ≤ 1 at h₂
  have h₃ : S ^ (1-l) ≤ 2 * R ^ (1-l) := by
    refine (Real.rpow_le_rpow hS.le hs (sub_nonneg.mpr hl'.le)).trans ?_
    rw [Real.mul_rpow (by norm_num) hR.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show 1-l ≤ 1 by linarith only [hl])).trans (Real.rpow_one _).le) (by positivity)
  refine ⟨?_, width_mono hl'.le hR hrs, ?_, ?_⟩ <;> linarith

theorem cutoff_decay (hR : 0 < R) (hs : 0 < s)
    (N : ℕ) :
    ((R / s) ^ ω) ^ (-(N : ℝ)) = (s / R) ^ (ω * N) := by
  rw [Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.inv_rpow (by positivity), inv_div]

/-- Deal with the two independent truncations in the same step. -/
theorem tail_loss (hR : 0 < R) (hrs : R ≤ S) (hs : 0 < s) (hst : s ≤ t)
    (hh : t / R ≤ 1) (hω : 0 < ω) {N : ℕ} (hN : 3 + η ≤ ω * N) :
    (R / t) ^ 3 * (((R / s) ^ ω) ^ (-(N : ℝ)) + ((S / t) ^ ω) ^ (-(N : ℝ))) ≤
      2 * (t / R) ^ η := by
  have hS := hR.trans_le hrs
  have ht := hs.trans_le hst
  rw [cutoff_decay hR hs, cutoff_decay hS ht]
  have hu := Real.rpow_le_rpow_of_exponent_ge (div_pos ht hR) hh hN
  have h₁ := (Real.rpow_le_rpow (div_pos hs hR).le
    (div_le_div_of_nonneg_right hst hR.le) (by positivity : 0 ≤ ω * N)).trans hu
  have h₂ := (Real.rpow_le_rpow (div_pos ht hS).le
    (div_le_div_of_nonneg_left ht.le hR hrs) (by positivity : 0 ≤ ω * N)).trans hu
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ (R/t)^3)).trans_eq
  rw [Real.rpow_add (div_pos ht hR), Real.rpow_ofNat]
  field_simp
  ring

theorem translation_loss (hR : 1 ≤ R) (hκ : 0 < κ) (ht : τ ≤ (1-l)*κ - 4*l)
    (hs : (1/2:ℝ) * R ^ (1-l) ≤ s) (hst : s ≤ t) :
    (R / t)^4 * s ^ (-κ) ≤ (16 * (1/2:ℝ)^(-κ)) * R ^ (-τ) := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hsp : 0 < (1/2:ℝ) * R ^ (1-l) := by positivity
  have he : R / t ≤ 2 * R ^ l := by
    refine (div_le_div_of_nonneg_left hp.le hsp (hs.trans hst)).trans_eq ?_
    rw [Real.rpow_sub hp, Real.rpow_one]
    field_simp
  apply (mul_le_mul (pow_le_pow_left₀ (div_nonneg hp.le (hsp.le.trans (hs.trans hst))) he 4)
    (Real.rpow_le_rpow_of_nonpos hsp hs (neg_nonpos.mpr hκ.le))
    (Real.rpow_nonneg (hsp.le.trans hs) _) (by positivity)).trans
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hp.le, mul_mul_mul_comm, ← Real.rpow_add hp]
  norm_num
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
    (by positivity)

theorem window_loss (hR : 1 ≤ R) (hη : 0 < η) (hτ : τ ≤ l * η)
    (ht : 0 < t) (ht' : t ≤ 3 * R ^ (1-l)) :
    (t / R) ^ η ≤ (3 : ℝ) ^ η * R ^ (-τ) := by
  have hp := zero_lt_one.trans_le hR
  apply (Real.rpow_le_rpow (div_pos ht hp).le (width_ratio hp ht') hη.le).trans
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
    (by positivity)

end StressTensor.Affine
end
