module

public import StressTensor.IsingIII.EvenCurrent.Null.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A real rotation carries a complex null vector into the first coordinate
plane. There it is a multiple of one of two polarizations, exchanged by
a proper half turn. This includes the zero vector and requires no
division by a component of the polarization. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

private theorem zero_angle (x y : ℝ) :
    ∃ t : ℝ, Real.sin (2 * t) * x + Real.cos (2 * t) * y = 0 := by
  let u : ℂ := ⟨x, y⟩
  refine ⟨-u.arg / 2, ?_⟩
  change Real.sin (2 * (-u.arg / 2)) * u.re + Real.cos (2 * (-u.arg / 2)) * u.im = 0
  rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_neg, Real.cos_neg,
    ← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_sin_arg u]
  ring

private theorem turn_re {i j : Fin 3} (h : i ≠ j) (t : ℝ) (z : Fin 3 → ℂ) :
    (turnVec i j t z j).re = Real.sin (2 * t) * (z i).re + Real.cos (2 * t) * (z j).re := by
  simp only [turnVec_j h, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem turn_im {i j : Fin 3} (h : i ≠ j) (t : ℝ) (z : Fin 3 → ℂ) :
    (turnVec i j t z j).im = Real.sin (2 * t) * (z i).im + Real.cos (2 * t) * (z j).im := by
  simp only [turnVec_j h, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]

/-- Orient the real part along the first axis, then turn the remaining
two imaginary coordinates into the second axis. -/
theorem turnVec_planar (z : Fin 3 → ℂ) :
    ∃ a b c : ℝ, turnVec 1 2 c (turnVec 0 2 b (turnVec 0 1 a z)) 2 = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨a, ha⟩ := zero_angle (z 0).re (z 1).re
  let u := turnVec 0 1 a z
  obtain ⟨b, hb⟩ := zero_angle (u 0).re (u 2).re
  let v := turnVec 0 2 b u
  have h₁ : (v 1).re = 0 := by
    rw [show v 1 = u 1 from turnVec_other h01.symm h12 b u, turn_re h01, ha]
  have h₂ : (v 2).re = 0 := (turn_re h02 b u).trans hb
  obtain ⟨c, hc⟩ := zero_angle (v 1).im (v 2).im
  refine ⟨a, b, c, ?_⟩
  change turnVec 1 2 c v 2 = 0
  apply Complex.ext
  · rw [turn_re h12, h₁, h₂, mul_zero, mul_zero, add_zero, Complex.zero_re]
  · exact (turn_im h12 c v).trans hc

private theorem planar_null (z : Fin 3 → ℂ) (h₂ : z 2 = 0) (hz : (∑ i, z i * z i) = 0) :
    z = z 0 • ![1, Complex.I, 0] ∨
      z = turnVec 1 2 (Real.pi / 2) (z 0 • ![1, Complex.I, 0]) := by
  rw [Fin.sum_univ_three, h₂, mul_zero, add_zero] at hz
  have he : z 1 ^ 2 = (z 0 * Complex.I) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    linear_combination hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · left
    funext i
    fin_cases i <;> simp [h₂, he]
  right
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  funext i
  fin_cases i
  · change z 0 = turnVec 1 2 _ _ 0
    rw [turnVec_other h01 h02]
    simp
  · change z 1 = turnVec 1 2 _ _ 1
    rw [turnVec_i h12, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi]
    simp [he]
  · change z 2 = turnVec 1 2 _ _ 2
    rw [turnVec_j h12, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi]
    simp [h₂]

/-- A property of the standard highest polarization, stable under complex
scalars and real coordinate rotations, holds on the entire null cone. -/
theorem null_induction (P : (Fin 3 → ℂ) → Prop) (hbase : P ![1, Complex.I, 0])
    (hscale : ∀ (c : ℂ) z, P z → P (c • z))
    (hturn : ∀ i j : Fin 3, i < j → ∀ (t : ℝ) z, P z → P (turnVec i j t z))
    (z : Fin 3 → ℂ) (hz : (∑ i, z i * z i) = 0) : P z := by
  obtain ⟨a, b, c, hc⟩ := turnVec_planar z
  let v := turnVec 1 2 c (turnVec 0 2 b (turnVec 0 1 a z))
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hv : (∑ i, v i * v i) = 0 := by
    unfold v
    rw [turnVec_square h12, turnVec_square h02, turnVec_square h01, hz]
  have hp : P v := by
    have hs := hscale (v 0) _ hbase
    rcases planar_null v hc hv with he | he
    · exact he.symm ▸ hs
    · exact he.symm ▸ hturn 1 2 (by decide) (Real.pi / 2) _ hs
  have h := hturn 0 1 (by decide) (-a) _ (hturn 0 2 (by decide) (-b) _
    (hturn 1 2 (by decide) (-c) v hp))
  unfold v at h
  rwa [turnVec_neg h12, turnVec_neg h02, turnVec_neg h01] at h

end StressTensor.IsingIII.EvenCurrent
