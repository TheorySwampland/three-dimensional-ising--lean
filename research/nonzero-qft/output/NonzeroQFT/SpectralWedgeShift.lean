module
public import Mathlib.Analysis.Fourier.FourierTransform
public import NonzeroQFT.SpectralWedgeContour
public import NonzeroQFT.SpectralWedgeDamping
public import NonzeroQFT.SpectralWedgeFourierPlane
import Mathlib.Tactic.Ring

/-! Fourier multipliers for the horizontal contour moves in §3.3 of the rotation audit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complex Real FourierTransform
open scoped Topology
namespace NonzeroQFT

private def modulated (f : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (c * z * I) * f z

private lemma modulated_line (f : ℂ → ℂ) (c x y : ℝ) :
    modulated f c (x + y * I) =
      (Real.exp (-c * y) : ℂ) * (Complex.exp ((c * x : ℝ) * I) * f (x + y * I)) := by
  rw [modulated, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma norm_modulated_line (f : ℂ → ℂ) (c x y : ℝ) :
    ‖modulated f c (x + y * I)‖ = Real.exp (-c * y) * ‖f (x + y * I)‖ := by
  rw [modulated_line, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  simp

private lemma modulated_line_eq_fourier (f : ℂ → ℂ) (ξ y : ℝ) :
    (∫ x : ℝ, modulated f (-2 * π * ξ) (x + y * I)) =
      (Real.exp (2 * π * ξ * y) : ℂ) * 𝓕 (fun x : ℝ => f (x + y * I)) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [modulated_line, smul_eq_mul]
  have h₁ : -(-2 * π * ξ) * y = 2 * π * ξ * y := by ring
  have h₂ : -2 * π * ξ * x = -2 * π * x * ξ := by ring
  rw [h₁, h₂]

/-- With mathlib’s Fourier normalization, an imaginary translation by `s` multiplies
the real-line Fourier transform by `exp (-2πsξ)`. Both signs of `s` are included. -/
theorem fourier_horizontal_shift (f : ℂ → ℂ) (s : ℝ)
    (hd : DifferentiableOn ℂ f {z | z.im ∈ uIcc 0 s}) (M : ℝ → ℝ)
    (hM : Integrable M) (hplus : Tendsto M atTop (𝓝 0)) (hminus : Tendsto M atBot (𝓝 0))
    (hbound : ∀ x y : ℝ, y ∈ uIcc 0 s → ‖f (x + y * I)‖ ≤ M x) (ξ : ℝ) :
    𝓕 (fun x : ℝ => f (x + s * I)) ξ =
      (Real.exp (-(2 * π) * s * ξ) : ℂ) * 𝓕 (fun x : ℝ => f (x : ℂ)) ξ := by
  let c := -2 * π * ξ
  let g := modulated f c
  let B := Real.exp (|c| * |s|)
  have hg : DifferentiableOn ℂ g {z | z.im ∈ uIcc 0 s} := by
    apply DifferentiableOn.mul _ hd
    fun_prop
  have hmajor (x y : ℝ) (hy : y ∈ uIcc 0 s) : ‖g (x + y * I)‖ ≤ B * M x := by
    have habs : |y| ≤ |s| := by simpa using abs_sub_left_of_mem_uIcc hy
    have hexp : Real.exp (-c * y) ≤ B := by
      apply Real.exp_le_exp.mpr
      calc -c * y ≤ |-c * y| := le_abs_self _
           _ = |c| * |y| := by rw [abs_mul, abs_neg]
           _ ≤ |c| * |s| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    rw [show g = modulated f c from rfl, norm_modulated_line]
    exact mul_le_mul hexp (hbound x y hy) (norm_nonneg _) (Real.exp_pos _).le
  have heq := integral_horizontal_shift g s hg (fun x => B * M x) (hM.const_mul B)
    (by simpa using hplus.const_mul B) (by simpa using hminus.const_mul B) hmajor
  change (∫ x : ℝ, modulated f (-2 * π * ξ) (x + s * I)) =
      (∫ x : ℝ, modulated f (-2 * π * ξ) x) at heq
  have hzero := modulated_line_eq_fourier f ξ 0
  simp only [mul_zero, ofReal_zero, zero_mul, add_zero, Real.exp_zero, ofReal_one, one_mul] at hzero
  rw [modulated_line_eq_fourier, hzero] at heq
  rw [← heq, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show -(2 * π) * s * ξ + 2 * π * ξ * s = 0 by ring]
  simp

namespace SpectralWedge

/-- An individually holomorphic logarithmic branch with the Gaussian bound furnished by
(A10) has the horizontal Fourier multiplier on each transverse slice. -/
theorem fourier_shift_of_gaussian {G : ℂ → ℝ → ℂ} {s C : ℝ}
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | z.im ∈ uIcc 0 s})
    (hb : ∀ x y t : ℝ, t ∈ uIcc 0 s →
      ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y)) (y ξ : ℝ) :
    𝓕 (fun x : ℝ => G (x + s * I) y) ξ =
      (Real.exp (-(2 * π) * s * ξ) : ℂ) * 𝓕 (fun x : ℝ => G x y) ξ :=
  fourier_horizontal_shift _ s (hd y) (fun x => C * spectralWedgeGaussian (x, y))
    ((integrable_spectralWedgeGaussian_slice y).const_mul C)
    (by simpa using (tendsto_spectralWedgeGaussian_slice_atTop y).const_mul C)
    (by simpa using (tendsto_spectralWedgeGaussian_slice_atBot y).const_mul C)
    (fun x t ht => hb x y t ht) ξ

/-- A contour move in the first logarithmic momentum acts on the full plane transform. -/
theorem spectralPlaneFourier_shift_fst {G : ℂ → ℝ → ℂ} {s C : ℝ}
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | z.im ∈ uIcc 0 s})
    (hb : ∀ x y t : ℝ, t ∈ uIcc 0 s →
      ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y))
    (h₀ : Integrable (fun p : ℝ × ℝ => G p.1 p.2))
    (hs : Integrable (fun p : ℝ × ℝ => G (p.1 + s * I) p.2)) (k : ℝ × ℝ) :
    spectralPlaneFourier (fun p => G (p.1 + s * I) p.2) k =
      (Real.exp (-(2 * π) * s * k.1) : ℂ) * spectralPlaneFourier (fun p => G p.1 p.2) k :=
  spectralPlaneFourier_mul_fst h₀ hs (fun ξ => (Real.exp (-(2 * π) * s * ξ) : ℂ)) k
    (ae_of_all _ fun y => fourier_shift_of_gaussian hd hb y k.1)

/-- The corresponding move in the second logarithmic momentum multiplies by the
second frequency. The function `G` takes its complex argument first. -/
theorem spectralPlaneFourier_shift_snd {G : ℂ → ℝ → ℂ} {s C : ℝ}
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | z.im ∈ uIcc 0 s})
    (hb : ∀ x y t : ℝ, t ∈ uIcc 0 s →
      ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y))
    (h₀ : Integrable (fun p : ℝ × ℝ => G p.2 p.1))
    (hs : Integrable (fun p : ℝ × ℝ => G (p.2 + s * I) p.1)) (k : ℝ × ℝ) :
    spectralPlaneFourier (fun p => G (p.2 + s * I) p.1) k =
      (Real.exp (-(2 * π) * s * k.2) : ℂ) * spectralPlaneFourier (fun p => G p.2 p.1) k :=
  spectralPlaneFourier_mul_snd h₀ hs (fun ξ => (Real.exp (-(2 * π) * s * ξ) : ℂ)) k
    (ae_of_all _ fun y => fourier_shift_of_gaussian hd hb y k.2)

end SpectralWedge

end NonzeroQFT
