module

public import NonzeroQFT.AngularInsertionHeight
public import NonzeroQFT.AngularStripGlue

/-! The rectangle centered below a target angle gives a common strip growth constant.
Its heat delay shrinks with the height, while its real width stays fixed. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex
open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Absorb the source's cubic heat loss and the harmonic-measure loss into the
angular growth envelope, with a constant independent of the height and cutoff. -/
theorem exists_angularHeightGrowthConstant {q₀ c M C t₀ freq : ℝ} (hC : 0 ≤ C)
    (ht₀ : 0 < t₀) (hf : 0 < freq) :
    ∃ D ≥ 0, ∀ b B v : ℝ, 0 ≤ b → 0 ≤ B →
      B ≤ C * (1 + (t₀ * Real.exp (-(b+1)))⁻¹ ^ 3) →
      v ≤ (6*M^2*(angularCutoffRatio q₀ c * B)) *
        (1 + 20*(1 + (freq*b - Real.log (1-Real.exp (-(2*freq)))))) →
      v ≤ D * (1+b) * Real.exp (3*b) := by
  let L := |Real.log (1 - Real.exp (-(2*freq)))|
  let K := angularCutoffRatio q₀ c * C * (1 + t₀⁻¹ ^ 3 * Real.exp 3)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (zero_le_one.trans (angularCutoffRatio_one_le q₀ c)) hC)
    (by positivity)
  have hL : 0 ≤ L := abs_nonneg _
  refine ⟨6*M^2*K*(21 + 20*(freq+L)), by positivity, ?_⟩
  intro b B v hb hB hsize hv
  have hBK : angularCutoffRatio q₀ c * B ≤ K * Real.exp (3*b) := by
    have h := angularCutoffRadius_sq_bound q₀ c hC hb hB hsize 0
    simpa only [angularCutoffRadius_sq _ _ hB, pow_zero, one_mul, mul_one, K] using h
  have htime : 1 + 20 * (1 + (freq*b - Real.log (1-Real.exp (-(2*freq))))) ≤
      (21 + 20*(freq+L)) * (1+b) := by
    have habs : -(Real.log (1-Real.exp (-(2*freq)))) ≤ L := neg_le_abs _
    nlinarith [mul_nonneg hL hb]
  apply hv.trans
  calc
    _ ≤ (6*M^2*(angularCutoffRatio q₀ c * B)) * ((21 + 20*(freq+L))*(1+b)) :=
      mul_le_mul_of_nonneg_left htime (mul_nonneg (by positivity)
        (mul_nonneg (zero_le_one.trans (angularCutoffRatio_one_le q₀ c)) hB))
    _ ≤ (6*M^2*(K * Real.exp (3*b))) * ((21 + 20*(freq+L))*(1+b)) := by gcongr
    _ = _ := by ring

/-- A local strip profile needs a height estimate at positive and negative
imaginary displacement about each real center. The real axis is handled by the
uniform real bound, so every rectangle used for propagation has positive height. -/
theorem angularStrip_growth_of_signed_heights {F : ℂ → ℂ} {t r q₀ c M C t₀ freq K₀ : ℝ}
    (hC : 0 ≤ C) (ht₀ : 0 < t₀) (hf : 0 < freq)
    (hreal : ∀ s : ℝ, |s-t| < r → ‖F s‖ ≤ K₀)
    (hcomplex : ∀ (s b : ℝ), |s-t| < r → 0 < b → ∀ sign : ℝ, |sign| = 1 →
      ∃ B : ℝ, 0 ≤ B ∧ B ≤ C * (1 + (t₀ * Real.exp (-(b+1)))⁻¹ ^ 3) ∧
        ‖F ((s : ℂ) + ((sign*b : ℝ) : ℂ)*I)‖ ≤
          (6*M^2*(angularCutoffRatio q₀ c * B)) *
            (1 + 20*(1 + (freq*b - Real.log (1-Real.exp (-(2*freq))))))) :
    ∃ D ≥ 0, ∀ z ∈ angularVerticalStrip t r, ‖F z‖ ≤ D * (1+|z.im|) * Real.exp (3*|z.im|) := by
  obtain ⟨D, hD, hnum⟩ := exists_angularHeightGrowthConstant (q₀ := q₀) (c := c) (M := M) hC ht₀ hf
  refine ⟨max K₀ D, hD.trans (le_max_right _ _), fun z hz => ?_⟩
  change |z.re-t| < r at hz
  by_cases hzero : z.im = 0
  · have hzre : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzero])
    simpa [hzero, hzre] using (hreal z.re hz).trans (le_max_left K₀ D)
  · let sign : ℝ := if 0 < z.im then 1 else -1
    have hsign : |sign| = 1 := by dsimp [sign]; split <;> norm_num
    have hprod : sign*|z.im| = z.im := by
      unfold sign
      split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_nonpos (le_of_not_gt h)]; ring
    obtain ⟨B,hB,hsize,hval⟩ := hcomplex z.re |z.im| hz (abs_pos.mpr hzero) sign hsign
    rw [hprod, Complex.re_add_im] at hval
    exact (hnum _ _ _ (abs_nonneg _) hB hsize hval).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right K₀ D) (by positivity))
        (Real.exp_nonneg _)

end NonzeroQFT
end
