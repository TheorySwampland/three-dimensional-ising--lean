module

public import UniqueCFT.Entropy.Inner.Radial.Weight
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pointwise lower bound for the folded arc reading, including the
angles outside the first half-turn. Only the error is paid from the
power-weighted full profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set UniqueCFT.Geometry.Polygon

/-- Both halves of the arc contribute on this single half-turn. -/
def foldedArc (n : ℕ) (r : ℝ) (f : ℝ → ℝ) :=
  (Ioo 0 (turn n / 2)).indicator (fun θ => 4 * n * r^2 * (radialWeight n θ * f θ))

variable {n : ℕ} {r θ p δ X : ℝ}

private theorem clip_power (hn : 2 ≤ n) (hp : p ∈ Ioc (0 : ℝ) 1) (hθ : 0 < θ) :
    min ((n : ℝ) * θ) 1 ≤ (n : ℝ)^p * min (θ^p) 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [mul_min_of_nonneg _ _ (rpow_nonneg (Nat.cast_nonneg _) _), mul_one,
    ← mul_rpow (Nat.cast_nonneg _) hθ.le]
  refine le_min ?_ ((min_le_right _ _).trans (one_le_rpow hn' hp.1.le))
  rcases le_total ((n : ℝ) * θ) 1 with h | h
  · rw [min_eq_left h]
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_ge (mul_pos (zero_lt_one.trans_le hn') hθ) h hp.2
  exact (min_le_right _ _).trans (one_le_rpow h hp.1.le)

theorem foldedArc_bound (hn : 2 ≤ n) (hp : p ∈ Ioc (0 : ℝ) 1)
    (hθ : θ ∈ Ioo 0 (π/2)) (hδ : 0 ≤ δ) (hX : 2 * (r^2 * sin θ * δ) ≤ X)
    {f : ℝ → ℝ} (hf : θ ∈ Ioo 0 (turn n / 2) → δ ≤ f θ) :
    sideFactor n * (2 * (r^2 * sin θ * δ)) ≤ foldedArc n r f θ +
      8 * (n:ℝ)^p * (min (θ^p) 1 * X) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.le.trans (half_le_self pi_pos.le))
  have hZ := mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (sq_nonneg r) hs) hδ)
  have he : 8 * min ((n : ℝ) * θ) 1 * (2 * (r^2 * sin θ * δ)) ≤
      8 * (n : ℝ)^p * (min (θ^p) 1 * X) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (clip_power hn hp hθ.1)
      (by norm_num : (0 : ℝ) ≤ 8)) hX hZ ?_).trans_eq (by ring)
    exact mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg hn'.le _)
      (le_min (rpow_nonneg hθ.1.le _) zero_le_one))
  refine le_trans ?_ (add_le_add_right he _)
  unfold foldedArc
  by_cases h : (n : ℝ) * θ < 1
  · have ht : θ ∈ Ioo 0 (turn n / 2) := by
      refine ⟨hθ.1, (mul_lt_mul_iff_right₀ hn').mp ?_⟩
      linarith only [h, turn_mul (show 0 < n by omega), pi_gt_three]
    rw [indicator_of_mem ht, min_eq_left h.le]
    have hw := radialWeight_nonneg_half hn (Ioo_subset_Icc_self ht)
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf ht) hw)
      (show 0 ≤ 4 * (n:ℝ) * r^2 by positivity)
    refine le_trans ?_ (add_le_add_left hu _)
    have hc := mul_le_mul_of_nonneg_left (radialWeight_error (Ioo_subset_Icc_self hθ))
      (mul_nonneg (mul_nonneg hn'.le (sq_nonneg r)) hδ)
    unfold sideFactor radialWeight
    linarith only [hc, mul_nonneg (mul_nonneg hn'.le hθ.1.le) hZ]
  · rw [min_eq_right (not_lt.mp h),mul_one]
    refine (mul_le_mul_of_nonneg_right (sideFactor_bounds hn).2 hZ).trans
      (le_add_of_nonneg_left ?_)
    by_cases ht : θ ∈ Ioo 0 (turn n / 2)
    · rw [indicator_of_mem ht]
      exact mul_nonneg (by positivity)
        (mul_nonneg (radialWeight_nonneg_half hn (Ioo_subset_Icc_self ht)) (hδ.trans (hf ht)))
    rw [indicator_of_notMem ht]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
