module

public import UniqueCFT.Analysis.Modular.Scalar
public import UniqueCFT.Analysis.Modular.Contour.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Resolvent multipliers on the closed interval, including both endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

/-- The real multiplier of the resolvent window. -/
def windowValue (u s : ℝ) : ℝ :=
  Real.exp (u / 2) * s * (1 - s) / (s + Real.exp u * (1 - s))

theorem window_den_pos (u : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < s + Real.exp u * (1 - s) := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
    positivity
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hs.2))

theorem continuous_windowValue :
    Continuous (fun p : ℝ × Axis => windowValue p.1 p.2.val) := by
  unfold windowValue
  exact Continuous.div (by fun_prop) (by fun_prop) fun p => (window_den_pos _ p.2.property).ne'

/-- A continuous complex multiplier in the bounded-transform coordinate. -/
def windowMap (u : ℝ) : C(Axis, ℂ) :=
  ⟨fun s => (windowValue u s.val : ℂ), Complex.continuous_ofReal.comp
    (continuous_windowValue.comp (continuous_const.prodMk continuous_id))⟩

@[simp] theorem windowMap_apply (u : ℝ) (s : Axis) :
    windowMap u s = (windowValue u s.val : ℂ) := rfl

theorem continuous_windowMap : Continuous windowMap :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (Complex.continuous_ofReal.comp continuous_windowValue)

theorem windowValue_eq (u : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    windowValue u s = Real.sqrt (s * (1 - s)) * Contour.k (u + logRatio s) := by
  rcases hs.1.eq_or_lt with h | hp
  · simp [← h, windowValue]
  rcases hs.2.eq_or_lt with h | hq
  · simp [h, windowValue]
  have ht : 0 < 1 - s := sub_pos.mpr hq
  have he : Real.exp (logRatio s) = (1 - s) / s := Real.exp_log (by positivity)
  have hsq : Real.sqrt (s * (1 - s)) * Real.exp (logRatio s / 2) = 1 - s := by
    apply (sq_eq_sq₀ (by positivity) ht.le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add, add_halves, he]
    field_simp
  rw [windowValue, Contour.k, add_div, Real.exp_add, Real.exp_add, he,
    ← mul_div_assoc, mul_left_comm, hsq]
  have hd := window_den_pos u hs
  field_simp

theorem norm_windowMap_le (u : ℝ) : ‖windowMap u‖ ≤ 1 := by
  refine ((windowMap u).norm_le zero_le_one).mpr fun s => ?_
  rw [windowMap_apply, Complex.norm_real, Real.norm_eq_abs, windowValue_eq u s.property,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Contour.k_pos _).le)]
  have hs : Real.sqrt (s.val * (1 - s.val)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith only [sq_nonneg (s.val - 1 / 2)]
  exact (mul_le_of_le_one_left (Contour.k_pos _).le hs).trans
    ((Contour.k_le_half _).trans (by norm_num))

end UniqueCFT.Modular
end
