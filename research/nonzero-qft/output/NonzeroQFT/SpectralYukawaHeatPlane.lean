module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The normalized heat kernel and its Fourier transform in two dimensions. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace NonzeroQFT

/-- The two-dimensional heat kernel at time `s`. -/
def heatPlane (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / (4 * Real.pi * s) * Real.exp (-‖y‖ ^ 2 / (4 * s))

private theorem heatPlane_exponent (s r : ℝ) :
    -r ^ 2 / (4 * s) = -(1 / (4 * s)) * r ^ 2 := by
  ring

/-- The planar heat kernel is integrable at positive time. -/
theorem integrable_heatPlane (s : ℝ) (hs : 0 < s) : Integrable (heatPlane s) := by
  unfold heatPlane
  apply Integrable.const_mul
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 2)) (b := ((1 / (4 * s) : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) 0 0
  simp only [zero_mul, add_zero] at h
  refine h.norm.congr ?_
  filter_upwards with y
  rw [Complex.norm_exp, heatPlane_exponent]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The planar heat kernel has total mass one at positive time. -/
theorem integral_heatPlane (s : ℝ) (hs : 0 < s) : (∫ y, heatPlane s y) = 1 := by
  simp_rw [heatPlane, heatPlane_exponent]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin]
  norm_num
  field_simp [hs.ne', Real.pi_ne_zero]

/-- In the convention with phase `-⟪p, y⟫ * I`, the heat kernel has multiplier
`exp (-s * ‖p‖ ^ 2)`. -/
theorem integral_heatPlane_fourier (s : ℝ) (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 2)) :
    (∫ y : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-(inner ℝ p y : ℂ) * Complex.I) * (heatPlane s y : ℂ)) =
      (Real.exp (-s * ‖p‖ ^ 2) : ℂ) := by
  let b : ℂ := ((1 / (4 * s) : ℝ) : ℂ)
  let a : ℂ := ((1 / (4 * Real.pi * s) : ℝ) : ℂ)
  have h_s : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h_pi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < b.re := by
    dsimp [b]
    positivity
  have h_integrand (y : EuclideanSpace ℝ (Fin 2)) :
      Complex.exp (-(inner ℝ p y : ℂ) * Complex.I) * (heatPlane s y : ℂ) =
        a * Complex.exp (-b * ‖y‖ ^ 2 + (-Complex.I) * (inner ℝ p y : ℂ)) := by
    rw [heatPlane, Complex.ofReal_mul, Complex.ofReal_exp, Complex.exp_add]
    rw [show ((-‖y‖ ^ 2 / (4 * s) : ℝ) : ℂ) = -b * ‖y‖ ^ 2 by
      dsimp [b]
      push_cast
      ring]
    rw [show (-Complex.I) * (inner ℝ p y : ℂ) =
      -(inner ℝ p y : ℂ) * Complex.I by ring]
    ring
  simp_rw [h_integrand]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    hb (-Complex.I) p, Fintype.card_fin]
  rw [show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  have ha : a * ((Real.pi : ℂ) / b) = 1 := by
    dsimp [a, b]
    push_cast
    field_simp [h_s, h_pi]
  rw [← mul_assoc, ha, one_mul, Complex.ofReal_exp]
  congr 1
  rw [neg_sq, Complex.I_sq]
  dsimp [b]
  push_cast
  field_simp [h_s]

end NonzeroQFT
