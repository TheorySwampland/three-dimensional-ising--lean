module

public import NonzeroQFT.SpectralWedgeShift
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

/-! One-dimensional Fourier inversion for the shifted logarithmic branches. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT.SpectralWedge

open Complex FourierTransform MeasureTheory Real Set

private theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) := by
  have hleft := (integrableOn_exp_mul_Iic ha 0).congr_fun
    (g := fun t : ℝ ↦ Real.exp (-a * |t|))
    (fun t ht ↦ by simp only [abs_of_nonpos (mem_Iic.mp ht), neg_mul_neg]) measurableSet_Iic
  have hright := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
    (g := fun t : ℝ ↦ Real.exp (-a * |t|))
    (fun t ht ↦ by simp only [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

/-- An interior shifted slice is recovered by inverse Fourier transformation of the weighted
real slice. The two strip edges give exponential decay on opposite frequency half-lines. -/
theorem gaussian_shift_eq_fourierInv {G : ℂ → ℝ → ℂ} {s α C : ℝ} (hs : |s| < α)
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | |z.im| ≤ α})
    (hb : ∀ x y t : ℝ, |t| ≤ α →
      ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y)) (x y : ℝ) :
    G (x + s * I) y = 𝓕⁻ (fun ξ : ℝ ↦
      (Real.exp (-(2 * π) * s * ξ) : ℂ) * 𝓕 (fun t : ℝ ↦ G t y) ξ) x := by
  have hα : 0 ≤ α := (abs_nonneg s).trans hs.le
  let f (r t : ℝ) : ℂ := G (t + r * I) y
  let M (t : ℝ) : ℝ := C * spectralWedgeGaussian (t, y)
  have hM : Integrable M := (integrable_spectralWedgeGaussian_slice y).const_mul C
  have hcont (r : ℝ) (hr : |r| ≤ α) : Continuous (f r) := by
    have hc : Continuous (fun t : ℝ ↦ (t : ℂ) + r * I) := by fun_prop
    apply continuousOn_univ.mp ((hd y).continuousOn.comp hc.continuousOn _)
    intro t _
    simpa [Complex.add_im, Complex.mul_im] using hr
  have hint (r : ℝ) (hr : |r| ≤ α) : Integrable (f r) :=
    hM.mono' (hcont r hr).aestronglyMeasurable (.of_forall fun t ↦ hb t y r hr)
  have hshift (r : ℝ) (hr : |r| ≤ α) (ξ : ℝ) :
      𝓕 (f r) ξ = (Real.exp (-(2 * π) * r * ξ) : ℂ) * 𝓕 (fun t : ℝ ↦ G t y) ξ := by
    have hsub {t : ℝ} (ht : t ∈ uIcc 0 r) : |t| ≤ α :=
      (by simpa using abs_sub_left_of_mem_uIcc ht : |t| ≤ |r|).trans hr
    exact fourier_shift_of_gaussian (fun u ↦ (hd u).mono fun _ hz ↦ hsub hz)
      (fun t u b ht ↦ hb t u b (hsub ht)) y ξ
  have hcompare (r : ℝ) (hr : |r| ≤ α) (ξ : ℝ) :
      𝓕 (f s) ξ = (Real.exp (2 * π * (r - s) * ξ) : ℂ) * 𝓕 (f r) ξ := by
    rw [hshift s hs.le, hshift r hr, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  let B : ℝ := ∫ t, M t
  have hfourier_bound (r : ℝ) (hr : |r| ≤ α) (ξ : ℝ) : ‖𝓕 (f r) ξ‖ ≤ B :=
    (Real.norm_fourier_le_integral_norm _ _).trans
      (integral_mono (hint r hr).norm hM fun t ↦ hb t y r hr)
  let a : ℝ := 2 * π * (α - |s|)
  have ha : 0 < a := mul_pos (mul_pos two_pos Real.pi_pos) (sub_pos.mpr hs)
  have hFourierMeas : AEStronglyMeasurable (𝓕 (f s)) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hint s hs.le)).aestronglyMeasurable
  have hFourierInt : Integrable (𝓕 (f s)) := by
    refine ((integrable_exp_neg_mul_abs ha).mul_const B).mono' hFourierMeas (.of_forall fun ξ ↦ ?_)
    let r : ℝ := if 0 ≤ ξ then -α else α
    have hr : |r| ≤ α := by
      by_cases hξ : 0 ≤ ξ <;> simp [r, hξ, abs_of_nonneg hα]
    have hrξ : r * ξ = -(α * |ξ|) := by
      by_cases hξ : 0 ≤ ξ
      · simp [r, hξ, abs_of_nonneg hξ, neg_mul]
      · simp [r, hξ, abs_of_nonpos (le_of_not_ge hξ), mul_neg]
    have hsξ : -(s * ξ) ≤ |s| * |ξ| := by
      simpa only [abs_neg, abs_mul] using le_abs_self (-(s * ξ))
    have hexponent : 2 * π * (r - s) * ξ ≤ -a * |ξ| := calc
      _ = (2 * π) * (r * ξ + -(s * ξ)) := by ring
      _ ≤ (2 * π) * (-(α * |ξ|) + |s| * |ξ|) := by
        rw [hrξ]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hsξ _) (by positivity)
      _ = _ := by dsimp [a]; ring
    rw [hcompare r hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (Real.exp_le_exp.mpr hexponent) (hfourier_bound r hr ξ)
      (norm_nonneg _) (Real.exp_nonneg _)
  change f s x = _
  rw [← funext (hshift s hs.le)]
  exact ((hint s hs.le).fourierInv_fourier_eq hFourierInt (hcont s hs.le).continuousAt).symm

end NonzeroQFT.SpectralWedge
