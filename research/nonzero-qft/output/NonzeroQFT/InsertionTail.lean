module

public import NonzeroQFT.InsertionTailMarkov
public import NonzeroQFT.InsertionTailOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The spectral tail of a point insertion

The logarithmic moment bound (A35) in §7.2 of the rotation audit yields (A36)
uniformly in the scale parameter. The measure is the scalar spectral measure of
the point vector. Its normalization is included in the moment constant.
-/

public section
noncomputable section

open MeasureTheory

namespace NonzeroQFT

/-- Logarithmic growth of even moments gives the doubly exponential second-moment
tail (A36). The threshold depends only on the moment constant and polynomial degree.
The decay constant is the universal positive number `log 2 / 2`. -/
theorem insertionTail_of_moment_bound (D : ℝ) (k : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (μ : Measure ℝ) (B R : ℝ), 0 < B → 0 ≤ R →
      q₀ ≤ R ^ 2 / B →
      (∀ N : ℕ, Integrable (fun s : ℝ => |s| ^ (2 * N)) μ ∧
        (∫ s : ℝ, |s| ^ (2 * N) ∂μ) ≤
          D * (1 + (N : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + N)) ^ N) →
      Real.sqrt (∫ s in {s : ℝ | R < |s|}, |s| ^ 2 ∂μ) ≤
        Real.sqrt B * Real.exp (-(Real.log 2 / 2) * Real.exp (R ^ 2 / (16 * B))) := by
  obtain ⟨q₀, hq₀, horder⟩ := insertionTail_exists_order D k
  refine ⟨q₀, hq₀, ?_⟩
  intro μ B R hB hR hq hmom
  let q := R ^ 2 / B
  have hRpos : 0 < R := lt_of_le_of_ne hR (by
    rintro rfl
    simp at hq
    linarith)
  obtain ⟨N, hN, hlog, hpoly⟩ := horder q hq
  let L := Real.log (Real.exp 1 + ((N + 1 : ℕ) : ℝ))
  let P := D * (1 + ((N + 1 : ℕ) : ℝ)) ^ (2 * k)
  change L ≤ q / 8 at hlog
  change P * L ≤ (2 : ℝ) ^ N at hpoly
  have hL : 0 ≤ L := Real.log_nonneg <|
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (le_add_of_nonneg_right (by positivity))
  have hratio : B * L / R ^ 2 ≤ 1 / 8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hRpos)).2
    have h := mul_le_mul_of_nonneg_left hlog hB.le
    calc
      _ ≤ B * (q / 8) := h
      _ = _ := by dsimp [q]; field_simp
  have ⟨hI, hM⟩ := hmom (N + 1)
  change (∫ s : ℝ, |s| ^ (2 * (N + 1)) ∂μ) ≤ P * (B * L) ^ (N + 1) at hM
  have htail : (∫ s in {s : ℝ | R < |s|}, |s| ^ 2 ∂μ) ≤
      B * (((1 / 2 : ℝ) ^ N) ^ 2) := calc
    _ ≤ _ := insertionTail_markov μ hRpos N hI
    _ ≤ P * (B * L) ^ (N + 1) / R ^ (2 * N) :=
      div_le_div_of_nonneg_right hM (by positivity)
    _ = B * ((P * L) * (B * L / R ^ 2) ^ N) := by
      rw [pow_succ, pow_mul, div_pow]
      ring
    _ ≤ B * ((2 : ℝ) ^ N * (1 / 8) ^ N) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      exact mul_le_mul hpoly (pow_le_pow_left₀ (by positivity) hratio N)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
      norm_num
  have hpow : (1 / 2 : ℝ) ^ N = Real.exp (-(N : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    simp
  calc
    _ ≤ Real.sqrt (B * (((1 / 2 : ℝ) ^ N) ^ 2)) := Real.sqrt_le_sqrt htail
    _ = Real.sqrt B * Real.exp (-(N : ℝ) * Real.log 2) := by
      rw [Real.sqrt_mul hB.le, Real.sqrt_sq (by positivity), hpow]
    _ ≤ Real.sqrt B * Real.exp (-(Real.log 2 / 2) * Real.exp (q / 16)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hN (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    _ = _ := by rw [show q / 16 = R ^ 2 / (16 * B) by dsimp [q]; rw [div_div, mul_comm B]]

end NonzeroQFT
