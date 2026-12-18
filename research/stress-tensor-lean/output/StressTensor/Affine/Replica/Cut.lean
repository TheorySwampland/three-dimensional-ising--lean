module

public import StressTensor.Affine.Replica.Power
public import StressTensor.Affine.Replica.Finite

/-! Pay the growing Laplace parameter and the number of unit boxes
simultaneously. The terminal spin error and the boundary cells use two
different powers of the same cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica.Power

open UniqueCFT.Observation.Signal

variable {δ ζ γ s M A : ℝ} {m n r B : ℕ} {u : Power δ ζ γ}

theorem Window.one (w : u.Window B s m n r) : 1 ≤ s :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans w.lower

theorem Window.amplitude (w : u.Window B s m n r) (hm : 1 ≤ M) (hM : M ≤ s^u.ε) :
    s^(20*u.ε) * M^3 ≤ s^(23*u.ε) := by
  have hs := zero_lt_one.trans_le w.one
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hm) hM 3)
    (Real.rpow_nonneg hs.le (20*u.ε))).trans_eq ?_
  rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
  push_cast
  ring_nf

theorem Window.initial (w : u.Window B s m n r) (hm : 1 ≤ M) (hM : M ≤ s^u.ε) :
    s^(20*u.ε) * M^3 * dyadicWidth (m+1) n ^ (3/2 - 2*γ) ≤ (2 : ℝ)^(3/2 - 2*γ) := by
  have hs := zero_lt_one.trans_le w.one
  have hx := dyadicWidth_pos (m+1) n
  have hβ : 0 < 3/2 - 2*γ := by linarith only [u.gamma]
  refine (mul_le_mul (w.amplitude hm hM) (Real.rpow_le_rpow hx.le w.width hβ.le)
    (by positivity) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), mul_left_comm,
    ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos w.one (by linarith only [u.early]))

theorem Window.loss (w : u.Window B s m n r) :
    dyadicWidth (m+1) n ^ (-(2*γ)) ≤ 4 * s^(2*u.α) := by
  let x := dyadicWidth (m+1) n
  have hx : 0 < x := dyadicWidth_pos _ _
  have hx' : x ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  calc
    _ ≤ x ^ (-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_ge hx hx' (by linarith only [u.gamma])
    _ = (x⁻¹)^2 := by rw [Real.rpow_neg hx.le, Real.rpow_two, inv_pow]
    _ ≤ (2 * s^u.α)^2 := pow_le_pow_left₀ (inv_nonneg.mpr hx.le) w.inverse _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans w.one)]
      norm_num [mul_comm u.α]

theorem Window.terminal (w : u.Window B s m n r) (hm : 1 ≤ M) (hM : M ≤ s^u.ε) :
    s^(20*u.ε) * M^3 * dyadicWidth (m+1) n ^ (-(2*γ)) *
        ((((r : ℝ) / (2:ℝ)^n)^ζ)^2 + 4 * s^(-δ)) ≤
      4 * ((4:ℝ)^ζ)^2 + 16 := by
  have hs := zero_lt_one.trans_le w.one
  have hx := dyadicWidth_pos (m+1) n
  have hratio := Real.rpow_le_rpow (by positivity) w.ratio u.gain.le
  refine (mul_le_mul (mul_le_mul (w.amplitude hm hM) w.loss (by positivity) (by positivity))
    (add_le_add_left (pow_le_pow_left₀ (by positivity) hratio 2) (4 * s^(-δ)))
    (by positivity) (by positivity)).trans ?_
  have hreg : s^(23*u.ε) * s^(2*u.α) * ((s^(u.α-δ))^ζ)^2 ≤ 1 := by
    rw [← Real.rpow_mul hs.le, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs,
      ← Real.rpow_add hs]
    push_cast
    exact Real.rpow_le_one_of_one_le_of_nonpos w.one (by linarith only [u.regular])
  have hbd : s^(23*u.ε) * s^(2*u.α) * s^(-δ) ≤ 1 := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]
    exact Real.rpow_le_one_of_one_le_of_nonpos w.one (by linarith only [u.boundary])
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hreg (sq_nonneg ((4:ℝ)^ζ)), hbd]

theorem cost_nonneg (hγ : γ < 3/4) (ha : 0 ≤ A) :
    0 ≤ cost (Fintype.card GridColor.Color) 8 A γ := by
  have hβ : 0 < 3/2 - 2*γ := by linarith only [hγ]
  have h := sub_pos.mpr (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hβ)
  unfold cost
  positivity

theorem Window.early_le (w : u.Window B s m n r) (hm : 1 ≤ M) (hM : M ≤ s^u.ε)
    (hA : 0 < A) :
    Replica.early M A γ (dyadicWidth (m+1) n) * s^(20*u.ε) ≤
      cost (Fintype.card GridColor.Color) 8 A γ * (2 : ℝ)^(3/2 - 2*γ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.initial hm hM) (cost_nonneg u.gamma hA.le))
  unfold Replica.early cost
  exact le_of_eq (by ring)

theorem Window.late_le (w : u.Window B s m n r) (hm : 1 ≤ M) (hM : M ≤ s^u.ε)
    (hA : 0 < A) :
    s^(20*u.ε) * late M A γ (dyadicWidth (m+1) n) (((r : ℝ) / (2 : ℝ)^n)^ζ) (s^(-δ)) ≤
      A * (4 * ((4:ℝ)^ζ)^2 + 16) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.terminal hm hM) hA.le)
  unfold late
  exact le_of_eq (by ring)

end StressTensor.Affine.Replica.Power
end
