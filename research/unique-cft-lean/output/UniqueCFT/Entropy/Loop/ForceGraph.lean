module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rounded shoulder in horizontal sections. The contact point is at
the origin. Using height as the variable absorbs the horizontal component
of the outward normal in the force integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real

/-- The tangent line at half-angle coordinate u, read at height y. -/
def tangent (k u y : ℝ) := (y + k * u ^ 2) / (2 * u)

/-- A circle of radius s up to its point of tangency, continued by
the tangent ray. Here u is the tangent of half the opening angle. -/
def reach (s u y : ℝ) : ℝ :=
  if y ≤ (2 * s - y) * u ^ 2 then √(y * (2 * s - y))
  else tangent (2 * s - y) u y

def abscissa (s β y : ℝ) : ℝ := reach s (tan (β / 2)) y

variable {u v k y s β γ : ℝ}

theorem circle_le_tangent (hk : 0 ≤ k) (hu : 0 < u) (hy : 0 ≤ y) :
    √(y * k) ≤ tangent k u y := by
  unfold tangent
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity : 0 < (2 * u) ^ 2)]
  nlinarith only [sq_nonneg (y - k * u ^ 2)]

theorem tangent_antitone (hu : 0 < u) (huv : u ≤ v) (hy : 0 ≤ y) (hv : k * v ^ 2 ≤ y) :
    tangent k v y ≤ tangent k u y := by
  have h : k * u * v ≤ y := by
    rcases le_total 0 k with hk | hk
    · have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv hk) (hu.trans_le huv).le
      rw [mul_assoc k v v, ← pow_two v] at ht
      exact ht.trans hv
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hk hu.le) (hu.trans_le huv).le).trans hy
  unfold tangent
  rw [div_le_div_iff₀ (by have := hu.trans_le huv; positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr h)]

theorem reach_antitone (s : ℝ) (hu : 0 < u) (huv : u ≤ v) (hy : 0 < y) :
    reach s v y ≤ reach s u y := by
  have hk (w : ℝ) (h : y ≤ (2 * s - y) * w ^ 2) : 0 ≤ 2 * s - y :=
    (pos_of_mul_pos_left (hy.trans_le h) (sq_nonneg _)).le
  unfold reach
  by_cases h : y ≤ (2 * s - y) * u ^ 2
  · have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huv 2) (hk _ h))
    rw [ite_eq_left h, ite_eq_left h']
  rw [ite_eq_right h]
  by_cases h' : y ≤ (2 * s - y) * v ^ 2
  · rw [ite_eq_left h']
    exact circle_le_tangent (hk _ h') hu hy.le
  rw [ite_eq_right h']
  exact tangent_antitone hu huv hy.le (le_of_not_ge h')

theorem abscissa_antitone (s : ℝ) (hβ : 0 < β) (hβγ : β ≤ γ) (hγ : γ < π) (hy : 0 < y) :
    abscissa s γ y ≤ abscissa s β y := by
  have h₁ : β / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have h₂ : γ / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  exact reach_antitone s (tan_pos_of_pos_of_lt_pi_div_two (by linarith) h₁.2)
    (strictMonoOn_tan.monotoneOn h₁ h₂ (by linarith)) hy

theorem measurable_abscissa {X : Type*} [MeasurableSpace X] {s β y : X → ℝ}
    (hs : Measurable s) (hβ : Measurable β) (hy : Measurable y) :
    Measurable (fun x => abscissa (s x) (β x) (y x)) := by
  simp only [abscissa, reach, tangent, tan_eq_sin_div_cos]
  apply Measurable.ite (measurableSet_le hy _)
  all_goals fun_prop

end UniqueCFT.Entropy.Sweep.Shoulder
end
