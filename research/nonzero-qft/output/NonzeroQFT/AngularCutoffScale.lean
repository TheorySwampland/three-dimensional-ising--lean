module

public import NonzeroQFT.AngularInsertion
public import NonzeroQFT.InsertionTail

/-! Calibrating the spectral threshold in (A36) against the dyadic errors used by
the angular rectangle theorem. All starting-scale constants are independent of height. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Real

/-- Starting energy ratio, allowing for the threshold in the spectral tail and its
double-exponential constant. -/
def angularCutoffRatio (q₀ c : ℝ) : ℝ := max (max 1 q₀) (16 * (1 + |Real.log c|))

/-- Radius of the j-th bounded middle insertion. -/
def angularCutoffRadius (q₀ c B : ℝ) (j : ℕ) : ℝ := 2^j * Real.sqrt (angularCutoffRatio q₀ c * B)

theorem angularCutoffRatio_one_le (q₀ c : ℝ) : 1 ≤ angularCutoffRatio q₀ c :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem angularCutoffRadius_succ (q₀ c B : ℝ) (j : ℕ) :
    angularCutoffRadius q₀ c B (j+1) = 2 * angularCutoffRadius q₀ c B j := by
  simp [angularCutoffRadius, pow_succ]; ring

theorem angularCutoffRadius_sq (q₀ c : ℝ) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    angularCutoffRadius q₀ c B j ^ 2 = 4^j * (angularCutoffRatio q₀ c * B) := by
  have hK := zero_le_one.trans (angularCutoffRatio_one_le q₀ c)
  rw [angularCutoffRadius, mul_pow, Real.sq_sqrt (mul_nonneg hK hB), ← pow_mul, mul_comm j 2, pow_mul]
  norm_num

theorem angularCutoffRadius_ge_sqrt (q₀ c : ℝ) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    Real.sqrt B ≤ angularCutoffRadius q₀ c B j := by
  have h := angularCutoffRatio_one_le q₀ c
  apply (Real.sqrt_le_sqrt (le_mul_of_one_le_left hB h)).trans
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))

theorem angularCutoffRadius_ratio_ge (q₀ c : ℝ) {B : ℝ} (hB : 0 < B) (j : ℕ) :
    q₀ ≤ angularCutoffRadius q₀ c B j ^ 2 / B := by
  rw [angularCutoffRadius_sq _ _ hB.le, ← mul_assoc, mul_div_cancel_right₀ _ hB.ne']
  exact ((le_max_right 1 q₀).trans (le_max_left _ _)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (angularCutoffRatio_one_le _ _))
      (one_le_pow₀ (by norm_num)))

/-- At the calibrated spectral radii the tail loss on the real edge dominates
the double exponential in the angular rectangle estimate. -/
theorem angularCutoffRadius_tail (q₀ : ℝ) {c B : ℝ} (hc : 0 < c) (hB : 0 < B) (j : ℕ) :
    Real.exp (-c * Real.exp (angularCutoffRadius q₀ c B j ^ 2 / (16*B))) ≤
      Real.exp (-Real.exp (4^j)) := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff, ← Real.exp_log hc, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.exp_log hc, angularCutoffRadius_sq _ _ hB.le]
  have hrat : 16*(1+|Real.log c|) ≤ angularCutoffRatio q₀ c := le_max_right _ _
  have hj : 1 ≤ (4 : ℝ)^j := one_le_pow₀ (by norm_num)
  have he : (4:ℝ)^j * (angularCutoffRatio q₀ c * B) / (16*B) =
      (4:ℝ)^j * angularCutoffRatio q₀ c / 16 := by field_simp
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hrat (zero_le_one.trans hj),
    mul_le_mul_of_nonneg_right hj (abs_nonneg (Real.log c)), neg_abs_le (Real.log c)]

/-- For t=t₀ exp(-(b+1)), a cubic bound on B_t gives the precise exponential
type three at the initial cutoff, with a constant independent of b. -/
theorem angularCutoffRadius_sq_bound (q₀ c : ℝ) {C t₀ B b : ℝ} (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hsize : B ≤ C * (1 + (t₀ * Real.exp (-(b+1)))⁻¹ ^ 3)) (j : ℕ) :
    angularCutoffRadius q₀ c B j^2 ≤
      (angularCutoffRatio q₀ c * C * (1 + t₀⁻¹^3 * Real.exp 3)) * Real.exp (3*b) * 4^j := by
  have hheat : (t₀ * Real.exp (-(b+1)))⁻¹ ^ 3 =
      t₀⁻¹ ^ 3 * Real.exp 3 * Real.exp (3*b) := by
    rw [mul_inv, ← Real.exp_neg, neg_neg, mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [hheat] at hsize
  have hB' : B ≤ C * ((1 + t₀⁻¹ ^ 3 * Real.exp 3) * Real.exp (3*b)) := hsize.trans (by
    rw [add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (Real.one_le_exp (by positivity : 0 ≤ 3*b)) _) hC)
  rw [angularCutoffRadius_sq _ _ hB]
  calc
    _ ≤ 4^j * (angularCutoffRatio q₀ c * (C * ((1 + t₀⁻¹ ^ 3 * Real.exp 3) * Real.exp (3*b)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB'
        (zero_le_one.trans (angularCutoffRatio_one_le _ _))) (by positivity)
    _ = _ := by ring

end NonzeroQFT
end
