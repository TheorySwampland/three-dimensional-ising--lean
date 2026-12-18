module

public import StressTensor.Affine.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Any odd integer side occurs as an exact power width at a real
physical radius. The comparison of truncation radii is uniform in
this side and does not require integer truncations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter

def liftRadius (l : ℝ) (s : ℕ) := (s : ℝ) ^ ((1-l)⁻¹)

def liftCutoff (l ω : ℝ) (s : ℕ) := Affine.cutoff l ω (liftRadius l s)

variable {s : ℕ} {l ω τ δ : ℝ}

theorem oddWidth_exact (hs : Odd s) : oddWidth s = s := by
  obtain ⟨k, rfl⟩ := hs
  unfold oddWidth
  have he : ⌊(↑(2*k+1 : ℕ) : ℝ) / 2⌋₊ = k := by
    refine (Nat.floor_eq_iff (by positivity)).mpr ?_
    push_cast
    constructor <;> linarith
  rw [he]

theorem lift_side (hl : l < 1) (hs : Odd s) : Affine.side l (liftRadius l s) = s := by
  unfold Affine.side liftRadius
  rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ (sub_pos.mpr hl).ne',
    Real.rpow_one, oddWidth_exact hs]

theorem lift_width (hl : l < 1) (hs : Odd s) : width l (liftRadius l s) = (s : ℝ) :=
  congrArg (Nat.cast : ℕ → ℝ) (lift_side hl hs)

theorem lift_large (h : Regime l ω δ τ) (hs : 1 ≤ s) : (s : ℝ) ≤ liftRadius l s := by
  have he : 1 ≤ (1-l)⁻¹ := (one_le_inv₀ (sub_pos.mpr h.width_lt_one)).mpr
    (sub_le_self _ h.width_pos.le)
  simpa only [Real.rpow_one, liftRadius] using (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ s by exact_mod_cast hs) he)

theorem lift_tendsto (hl : l < 1) : Tendsto (liftRadius l) atTop atTop :=
  (tendsto_rpow_atTop (inv_pos.mpr (sub_pos.mpr hl))).comp tendsto_natCast_atTop_atTop

theorem lift_cutoff_tendsto (h : Regime l ω δ τ) : Tendsto (liftCutoff l ω) atTop atTop :=
  (Affine.cutoff_tendsto h).comp (lift_tendsto h.width_lt_one)

/-- A finite geometric sum. The constant is independent of the function,
of the smaller cutoff and of the number of doublings between endpoints. -/
theorem dyadic_uniform {F : ℝ → ℝ} {p B : ℝ} (hp : p ≤ -1) (hb : 0 ≤ B)
    (he : ∀ x y : ℝ, 4 ≤ x → x ≤ y → y ≤ 2 * x → |F y - F x| ≤ B * x ^ p) :
    ∀ x y : ℝ, 4 ≤ x → x ≤ y → |F y - F x| ≤ (2 * B) * x ^ p := by
  have hd : (2 : ℝ) ^ p ≤ 1 / 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
    simpa only [Real.rpow_neg_one, one_div] using h
  have h (n : ℕ) : ∀ x y : ℝ, 4 ≤ x → x ≤ y → y ≤ 2 ^ n * x →
      |F y - F x| ≤ 2 * B * x ^ p := by
    induction n with
    | zero =>
      intro x y hx hxy hy
      have hy' : 0 < y := by linarith only [hx,hxy]
      rw [pow_zero, one_mul] at hy
      rw [le_antisymm hxy hy, sub_self, abs_zero]
      positivity
    | succ n ih =>
      intro x y hx hxy hy
      have hx' : 0 < x := by linarith only [hx]
      by_cases ht : y ≤ 2 * x
      · exact (he x y hx hxy ht).trans (mul_le_mul_of_nonneg_right
          (by linarith only [hb]) (by positivity))
      rw [pow_succ, mul_assoc] at hy
      have h₁ := ih (2*x) y (by linarith only [hx]) (le_of_not_ge ht) hy
      have h₂ := he x (2*x) hx (by linarith only [hx]) le_rfl
      rw [Real.mul_rpow (by norm_num) hx'.le] at h₁
      refine (abs_sub_le _ (F (2*x)) _).trans ((add_le_add h₁ h₂).trans ?_)
      have h₃ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ B * x ^ p)
      linarith only [h₃]
  intro x y hx hxy
  have hx' : 0 < x := by linarith only [hx]
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near ((one_le_div hx').mpr hxy)
    (by norm_num : (1:ℝ) < 2)
  exact h (n+1) x y hx hxy ((div_lt_iff₀ hx').mp hn).le

end StressTensor.Unit
end
