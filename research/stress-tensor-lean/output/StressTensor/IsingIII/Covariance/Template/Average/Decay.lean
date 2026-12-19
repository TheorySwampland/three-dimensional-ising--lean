module

public import StressTensor.IsingIII.Covariance.Template.Average.Geometry
import Mathlib.Tactic.Positivity

/-! Uniform little-o bounds after a fixed list of averages. An extra
average may be added freely and each difference raises the exponent. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Average

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

/-- At every sufficiently distant center the averaged value is o(n⁻ᵐ),
uniformly outside a fixed multiple of the averaging scale. -/
def Decay (m : ℕ) (f : Site → ℝ) : Prop :=
  ∃ (v : List Site) (R : ℕ), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ x : Site, R * n ≤ latticeRadius x → (n : ℝ) ^ m * |window v n f x| ≤ ε

variable {m n : ℕ} {f g : Site → ℝ}

theorem Decay.of_uniform (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ x : Site, 2 * n ≤ latticeRadius x → (n : ℝ) ^ m * |f x| ≤ ε) : Decay m f :=
  ⟨[], 2, h⟩

theorem Decay.zero (m : ℕ) : Decay m (fun _ => 0) := by
  apply of_uniform
  intro ε hε
  exact Eventually.of_forall fun _ _ _ => by simpa using hε.le

theorem extend_bound (u v : List Site) {R : ℕ} {ε : ℝ} (hn : 0 < n)
    (h : ∀ x : Site, R * n ≤ latticeRadius x → (n : ℝ) ^ m * |window v n f x| ≤ ε)
    (x : Site) (hx : (R + reach u) * n ≤ latticeRadius x) :
    (n : ℝ) ^ m * |window u n (window v n f) x| ≤ ε := by
  have hpos : 0 < (n : ℝ) ^ m := by positivity
  apply (le_div_iff₀' hpos).mp
  exact abs_window_le u hn fun y hy => (le_div_iff₀' hpos).mpr (h _ (far_add hx hy))

theorem Decay.add (hf : Decay m f) (hg : Decay m g) : Decay m (fun x => f x + g x) := by
  obtain ⟨u, R, hu⟩ := hf
  obtain ⟨v, S, hv⟩ := hg
  refine ⟨u ++ v, max (R + reach v) (S + reach u), fun ε hε => ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hu _ (half_pos hε), hv _ (half_pos hε)]
    with n hn hf hg
  intro x hx
  have h₁ := extend_bound v u hn hf x ((Nat.mul_le_mul_right n (le_max_left _ _)).trans hx)
  have h₂ := extend_bound u v hn hg x ((Nat.mul_le_mul_right n (le_max_right _ _)).trans hx)
  rw [window_comm] at h₁
  rw [window_add, window_append, window_append]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity : 0 ≤ (n : ℝ) ^ m)).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (add_halves _)

theorem Decay.scale (c : ℝ) (hf : Decay m f) : Decay m (fun x => c * f x) := by
  obtain ⟨v, R, hv⟩ := hf
  refine ⟨v, R, fun ε hε => ?_⟩
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [hv _ (div_pos hε hc)] with n hn
  intro x hx
  rw [window_scale, abs_mul, mul_left_comm]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans ((le_div_iff₀' hc).mp (hn x hx))

theorem Decay.sub (hf : Decay m f) (hg : Decay m g) : Decay m (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Decay.diff (d : Site) (hf : Decay m f) :
    Decay (m + 1) (fun x => f (x + d) - f x) := by
  obtain ⟨v, R, hv⟩ := hf
  refine ⟨d :: v, R + latticeRadius d, fun ε hε => ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hv _ (half_pos hε)] with n hn h
  intro x hx
  have h₁ := h _ (far_add hx (radius_step (le_refl n) d))
  have h₂ := h x ((Nat.mul_le_mul_right n (Nat.le_add_right _ _)).trans hx)
  rw [window_diff, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ)), pow_succ, mul_assoc,
    mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity : 0 ≤ (n : ℝ) ^ m)).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (add_halves _)

end StressTensor.IsingIII.Covariance.Template.Average
end
