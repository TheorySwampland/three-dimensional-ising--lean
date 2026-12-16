module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local exponents for collision estimates

The overlap dose on a box of width `w` is `c * w ^ (-2 * kappa γ)`.
Factoring the square bound for the weighted moment gives one factor
`w ^ kappa γ` for every label that remains in the integral.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

/-- Width exponent of one integrated label. -/
def kappa (γ : ℝ) : ℝ := 3 / 2 - γ

/-- Gain for a colliding pair after the inverse distance has cancelled. -/
def beta (γ : ℝ) : ℝ := 3 / 2 - 2 * γ

/-- Strength for the auxiliary observation on a box. -/
def dose (γ c w : ℝ) : ℝ := c * w ^ (2 * γ - 3)

/-- Constant per label after taking the square root in the overlap bound. -/
def labelConstant (K c : ℝ) : ℝ := Real.sqrt (2 * K) * Real.sqrt c⁻¹

variable {γ c K a I : ℝ} {m : ℕ} {w : Fin m → ℝ}

theorem beta_pos (h : γ < 3 / 4) : 0 < beta γ := by unfold beta; linarith

theorem kappa_pos (h : γ < 3 / 4) : 0 < kappa γ := by unfold kappa; linarith

theorem dose_pos (hc : 0 < c) {u : ℝ} (hu : 0 < u) : 0 < dose γ c u :=
  mul_pos hc (Real.rpow_pos_of_pos hu _)

theorem labelConstant_nonneg : 0 ≤ labelConstant K c :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem inv_dose {u : ℝ} (hu : 0 < u) :
    (dose γ c u)⁻¹ = c⁻¹ * (u ^ kappa γ) ^ 2 := by
  rw [dose, mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_mul_natCast hu.le]
  congr 2
  unfold kappa
  norm_num
  ring

theorem prod_inv_dose (hw : ∀ i, 0 < w i) :
    (∏ i, (dose γ c (w i))⁻¹) = (c⁻¹) ^ m * (∏ i, w i ^ kappa γ) ^ 2 := by
  simp only [inv_dose (hw _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow]

/-- Conversion of the squared overlap estimate to a factorial bound.
For zero labels the normalized spin average is bounded directly by `a`. -/
theorem sqrt_overlap_bound (hK : 1 ≤ K) (hc : 0 < c) (ha : 0 ≤ a)
    (hw : ∀ i, 0 < w i) (h0 : m = 0 → I ≤ a ^ 2)
    (h : 0 < m → I ≤ 2 * K * a ^ 2 * (m.factorial : ℝ) *
      ∏ i, (dose γ c (w i))⁻¹) :
    Real.sqrt I ≤ labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) *
      a * ∏ i, w i ^ kappa γ := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simpa [ha] using (Real.sqrt_le_sqrt (h0 rfl))
  have hK1 : 1 ≤ 2 * K := by linarith
  have hK0 : 0 ≤ 2 * K := zero_le_one.trans hK1
  have he : 1 ≤ Real.sqrt (2 * K) :=
    by simpa using Real.sqrt_le_sqrt hK1
  have hp := le_self_pow₀ he hm.ne'
  have hw' : 0 ≤ ∏ i, w i ^ kappa γ :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hw i).le _
  have hm' := h hm
  rw [prod_inv_dose hw] at hm'
  calc
    _ ≤ Real.sqrt (2 * K) * Real.sqrt c⁻¹ ^ m * Real.sqrt (m.factorial : ℝ) *
        a * ∏ i, w i ^ kappa γ := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, hm'.trans_eq ?_⟩
      simp only [mul_pow, Real.sq_sqrt hK0, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [pow_right_comm (Real.sqrt c⁻¹), Real.sq_sqrt (inv_nonneg.mpr hc.le)]
      ring
    _ ≤ _ := by
      rw [labelConstant, mul_pow]
      gcongr

end UniqueCFT.Observation.Collision
end
