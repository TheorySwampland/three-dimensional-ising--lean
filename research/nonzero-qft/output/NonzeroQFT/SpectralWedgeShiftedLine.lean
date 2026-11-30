module

public import NonzeroQFT.SpectralWedgeShiftInverse
public import NonzeroQFT.SpectralWedgeSliceMeasurable

/-!
# Interior horizontal lines of a logarithmic branch

A Gaussian bound on the larger closed strip gives Fourier inversion on each
smaller line. The inverse transform of the real data makes the line jointly
measurable in both real coordinates. This supplies the integrability needed
to move the full two-dimensional Fourier contour.
-/

@[expose] public section
noncomputable section
namespace NonzeroQFT.SpectralWedge

open Complex MeasureTheory Set
open scoped FourierTransform

variable {G : ℂ → ℝ → ℂ} {s α C : ℝ}

/-- Real-plane measurability propagates to every smaller imaginary shift. -/
theorem measurable_gaussian_shift (hs : |s| < α)
    (h₀ : Measurable (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | |z.im| ≤ α})
    (hb : ∀ x y t : ℝ, |t| ≤ α → ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y)) :
    Measurable (fun p : ℝ × ℝ => G (p.1 + s * I) p.2) := by
  let m (ξ : ℝ) : ℂ := Real.exp (-(2 * Real.pi) * s * ξ)
  have hm : Measurable m := by unfold m; fun_prop
  convert measurable_fourierInv_weighted_slice h₀ hm using 1
  funext p
  exact gaussian_shift_eq_fourierInv hs hd hb p.1 p.2

/-- The same propagation holds for almost-everywhere measurable real data. -/
theorem aestronglyMeasurable_gaussian_shift (hs : |s| < α)
    (h₀ : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) volume)
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | |z.im| ≤ α})
    (hb : ∀ x y t : ℝ, |t| ≤ α → ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => G (p.1 + s * I) p.2) volume := by
  let m (ξ : ℝ) : ℂ := Real.exp (-(2 * Real.pi) * s * ξ)
  have hm : Measurable m := by unfold m; fun_prop
  convert aestronglyMeasurable_fourierInv_weighted_slice h₀ hm using 1
  funext p
  exact gaussian_shift_eq_fourierInv hs hd hb p.1 p.2

private lemma abs_le_of_mem_strip_segment (h : |s| ≤ α) {t : ℝ} (ht : t ∈ uIcc 0 s) :
    |t| ≤ α :=
  le_trans (by simpa using abs_sub_left_of_mem_uIcc ht : |t| ≤ |s|) h

/-- The first-coordinate line belongs to both `L¹` and `L²`. Shifting it gives
the pointwise Fourier multiplier on the full plane. -/
theorem gaussian_shift_fst (hs : |s| < α)
    (h₀ : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) volume)
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | |z.im| ≤ α})
    (hb : ∀ x y t : ℝ, |t| ≤ α → ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y)) :
    Integrable (fun p : ℝ × ℝ => G (p.1 + s * I) p.2) ∧
    MemLp (fun p : ℝ × ℝ => G (p.1 + s * I) p.2) 2 volume ∧
    ∀ k : ℝ × ℝ, spectralPlaneFourier (fun p => G (p.1 + s * I) p.2) k =
      (Real.exp (-(2 * Real.pi) * s * k.1) : ℂ) * spectralPlaneFourier (fun p => G p.1 p.2) k := by
  have hsm := aestronglyMeasurable_gaussian_shift hs h₀ hd hb
  obtain ⟨h₁, h₂⟩ := integrable_memLp_of_spectralWedgeGaussian_bound hsm
    (fun p => hb p.1 p.2 s hs.le)
  have hzero : |(0 : ℝ)| ≤ α := by simpa using (abs_nonneg s).trans hs.le
  have hbase := integrable_memLp_of_spectralWedgeGaussian_bound h₀
    (fun p => by simpa using hb p.1 p.2 0 hzero)
  exact ⟨h₁, h₂, spectralPlaneFourier_shift_fst
    (fun y => (hd y).mono fun _ hz => abs_le_of_mem_strip_segment hs.le hz)
    (fun x y t ht => hb x y t (abs_le_of_mem_strip_segment hs.le ht)) hbase.1 h₁⟩

/-- The second-coordinate line gives the multiplier of the second frequency.
The branch takes the complex momentum as its first argument. -/
theorem gaussian_shift_snd (hs : |s| < α)
    (h₀ : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) volume)
    (hd : ∀ y, DifferentiableOn ℂ (fun z => G z y) {z | |z.im| ≤ α})
    (hb : ∀ x y t : ℝ, |t| ≤ α → ‖G (x + t * I) y‖ ≤ C * spectralWedgeGaussian (x, y)) :
    Integrable (fun p : ℝ × ℝ => G (p.2 + s * I) p.1) ∧
    MemLp (fun p : ℝ × ℝ => G (p.2 + s * I) p.1) 2 volume ∧
    ∀ k : ℝ × ℝ, spectralPlaneFourier (fun p => G (p.2 + s * I) p.1) k =
      (Real.exp (-(2 * Real.pi) * s * k.2) : ℂ) * spectralPlaneFourier (fun p => G p.2 p.1) k := by
  obtain ⟨h₁, h₂, _⟩ := gaussian_shift_fst hs h₀ hd hb
  have hzero : |(0 : ℝ)| < α := by simpa using (abs_nonneg s).trans_lt hs
  have hbase : Integrable (fun p : ℝ × ℝ => G p.1 p.2) := by
    simpa using (gaussian_shift_fst hzero h₀ hd hb).1
  exact ⟨h₁.swap, h₂.comp_measurePreserving Measure.measurePreserving_swap,
    spectralPlaneFourier_shift_snd
      (fun y => (hd y).mono fun _ hz => abs_le_of_mem_strip_segment hs.le hz)
      (fun x y t ht => hb x y t (abs_le_of_mem_strip_segment hs.le ht)) hbase.swap h₁.swap⟩

end NonzeroQFT.SpectralWedge
