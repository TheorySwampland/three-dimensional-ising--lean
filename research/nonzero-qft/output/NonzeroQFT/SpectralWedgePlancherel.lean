module

public import NonzeroQFT.SpectralWedgeFourier
public import NonzeroQFT.SpectralWedgeFourierPlane
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier estimates from the four coordinate shifts

The two signs on each coordinate produce the maximum-norm weight in (A11).
Fourier inversion identifies the real slice of the joint integral in logarithmic coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff

namespace NonzeroQFT.SpectralWedge

section EuclideanPlancherel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem classical_fourier_ae_eq_lp {f : V → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume] (𝓕 f : V → ℂ) := by
  have hcont : Continuous (𝓕 f : V → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hleft : LocallyIntegrable (⇑(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure V))) :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hleft hcont.locallyIntegrable
  intro g hgs hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  let ψ : 𝓢(V, ℂ) := hgc'.toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have hψ (x : V) : ψ x = (g x : ℂ) := rfl
  have hsmul (x : V) (z : ℂ) : g x • z = ψ x • z := by
    rw [hψ]
    rfl
  simp only [hsmul]
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  calc
    (∫ x, 𝓕 ψ x • (hf₂.toLp f) x) = ∫ x, 𝓕 ψ x • f x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, ψ x • 𝓕 f x := by
      simp only [SchwartzMap.fourier_coe]
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (f := (ψ : V → ℂ)) (g := f) (L := innerₗ V) (μ := volume) (ν := volume)
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ ψ.integrable hf
      rw [flip_innerₗ] at hflip
      exact hflip

private theorem classical_fourier_memLp_two {f : V → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (𝓕 f : V → ℂ) 2 :=
  (Lp.memLp (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure V))).ae_eq
    (classical_fourier_ae_eq_lp hf hf₂)

private theorem integral_norm_sq_eq_lp_norm_sq (u : Lp ℂ 2 (volume : Measure V)) :
    ∫ x, ‖u x‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change _ = (∫ x, inner ℂ (u x) (u x)).re
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)]
  apply integral_congr_ae
  filter_upwards with x
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (u x)

private theorem classical_fourier_integral_norm_sq {f : V → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2) : ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  calc
    ∫ x, ‖𝓕 f x‖ ^ 2
      = ∫ x, ‖(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure V)) x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [classical_fourier_ae_eq_lp hf hf₂] with x hx
        rw [hx]
    _ = ‖(𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure V))‖ ^ 2 :=
      integral_norm_sq_eq_lp_norm_sq _
    _ = ‖hf₂.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ x, ‖(hf₂.toLp f) x‖ ^ 2 := (integral_norm_sq_eq_lp_norm_sq _).symm
    _ = ∫ x, ‖f x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]

end EuclideanPlancherel

private theorem spectralPlaneFourier_comp_coordinates (f : ℝ × ℝ → ℂ) :
    spectralPlaneFourier f ∘ spectralPlaneCoordinates = 𝓕 (f ∘ spectralPlaneCoordinates) := by
  ext p
  rw [Function.comp_apply, spectralPlaneFourier_eq_fourier_euclidean,
    MeasurableEquiv.symm_apply_apply]
  rfl

/-- The transform of an integrable datum is continuous on the frequency plane. -/
theorem continuous_spectralPlaneFourier {f : ℝ × ℝ → ℂ} (hf : Integrable f) :
    Continuous (spectralPlaneFourier f) := by
  have hg := measurePreserving_spectralPlaneCoordinates.integrable_comp_of_integrable hf
  have hcont : Continuous (𝓕 (f ∘ spectralPlaneCoordinates)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  rw [← spectralPlaneFourier_comp_coordinates] at hcont
  simpa only [Function.comp_assoc, MeasurableEquiv.self_comp_symm, Function.comp_id] using
    hcont.comp continuous_spectralPlaneCoordinates_symm

/-- The ordinary Fourier integral of a plane `L¹ ∩ L²` function lies in `L²`. -/
theorem memLp_spectralPlaneFourier {f : ℝ × ℝ → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2 volume) : MemLp (spectralPlaneFourier f) 2 volume := by
  have h := classical_fourier_memLp_two
    (measurePreserving_spectralPlaneCoordinates.integrable_comp_of_integrable hf)
    (h₂.comp_measurePreserving measurePreserving_spectralPlaneCoordinates)
  rw [← spectralPlaneFourier_comp_coordinates] at h
  simpa only [Function.comp_assoc, MeasurableEquiv.self_comp_symm, Function.comp_id] using
    h.comp_measurePreserving measurePreserving_spectralPlaneCoordinates.symm

/-- Plancherel's identity for the two-dimensional Fourier integral. -/
theorem integral_norm_sq_spectralPlaneFourier {f : ℝ × ℝ → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2 volume) : ∫ p, ‖spectralPlaneFourier f p‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := classical_fourier_integral_norm_sq
    (measurePreserving_spectralPlaneCoordinates.integrable_comp_of_integrable hf)
    (h₂.comp_measurePreserving measurePreserving_spectralPlaneCoordinates)
  rw [← spectralPlaneFourier_comp_coordinates] at h
  rw [← measurePreserving_spectralPlaneCoordinates.integral_comp'
      (fun p => ‖spectralPlaneFourier f p‖ ^ 2),
    ← measurePreserving_spectralPlaneCoordinates.integral_comp' (fun x => ‖f x‖ ^ 2)]
  exact h

/-- Inversion on the real plane in the convention of the joint inverse integral. -/
theorem spectralWedgeIntegral_fourier_real {f : ℝ × ℝ → ℂ} (hcont : Continuous f)
    (hf : Integrable f) (hFourier : Integrable (spectralPlaneFourier f)) (x : ℝ × ℝ) :
    spectralWedgeIntegral (spectralPlaneFourier f) ((x.1 : ℂ), (x.2 : ℂ)) = f x := by
  have hg := measurePreserving_spectralPlaneCoordinates.integrable_comp_of_integrable hf
  have hFourier' := measurePreserving_spectralPlaneCoordinates.integrable_comp_of_integrable hFourier
  rw [spectralPlaneFourier_comp_coordinates] at hFourier'
  calc
    _ = 𝓕⁻ (𝓕 (f ∘ spectralPlaneCoordinates)) (spectralPlaneCoordinates.symm x) := by
      rw [← spectralPlaneFourier_comp_coordinates, Real.fourierInv_eq', spectralWedgeIntegral,
        ← measurePreserving_spectralPlaneCoordinates.integral_comp']
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply,
        spectralPlaneCoordinates_inner, smul_eq_mul, spectralWedgeIntegrand]
      rw [mul_comm (spectralPlaneFourier f (spectralPlaneCoordinates p))]
      congr 2
      push_cast
      ring
    _ = f x := by
      rw [(hcont.comp continuous_spectralPlaneCoordinates).fourierInv_fourier_eq hg hFourier']
      simp

/-- The largest absolute coordinate is represented by one of the four signed coordinates. -/
private theorem norm_eq_signed_coordinate (p : ℝ × ℝ) :
    ‖p‖ = p.1 ∨ ‖p‖ = -p.1 ∨ ‖p‖ = p.2 ∨ ‖p‖ = -p.2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h]
    rcases le_total 0 p.2 with hp | hp
    · exact Or.inr (Or.inr (Or.inl (abs_of_nonneg hp)))
    · exact Or.inr (Or.inr (Or.inr (abs_of_nonpos hp)))
  · rw [max_eq_left h]
    rcases le_total 0 p.1 with hp | hp
    · exact Or.inl (abs_of_nonneg hp)
    · exact Or.inr (Or.inl (abs_of_nonpos hp))

private theorem norm_exp_mul (a : ℝ) (z : ℂ) :
    ‖(Real.exp a : ℂ) * z‖ = ‖z‖ * Real.exp a := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]

/-- The four signed contour shifts give the maximum-norm weight of (A11).
The exponents include the `2π` of the Fourier character. -/
theorem spectralWedgeL2_of_fourier_shifts {α : ℝ}
    {f fstPos fstNeg sndPos sndNeg : ℝ × ℝ → ℂ} (hf : Integrable f)
    (hfstPosLp : Integrable fstPos ∧ MemLp fstPos 2 volume)
    (hfstNegLp : Integrable fstNeg ∧ MemLp fstNeg 2 volume)
    (hsndPosLp : Integrable sndPos ∧ MemLp sndPos 2 volume)
    (hsndNegLp : Integrable sndNeg ∧ MemLp sndNeg 2 volume)
    (hfstPos : ∀ p, spectralPlaneFourier fstPos p =
      (Real.exp (2 * Real.pi * α * p.1) : ℂ) * spectralPlaneFourier f p)
    (hfstNeg : ∀ p, spectralPlaneFourier fstNeg p =
      (Real.exp (2 * Real.pi * α * -p.1) : ℂ) * spectralPlaneFourier f p)
    (hsndPos : ∀ p, spectralPlaneFourier sndPos p =
      (Real.exp (2 * Real.pi * α * p.2) : ℂ) * spectralPlaneFourier f p)
    (hsndNeg : ∀ p, spectralPlaneFourier sndNeg p =
      (Real.exp (2 * Real.pi * α * -p.2) : ℂ) * spectralPlaneFourier f p) :
    SpectralWedgeL2 (2 * Real.pi * α) (spectralPlaneFourier f) := by
  have hsum := (((memLp_spectralPlaneFourier hfstPosLp.1 hfstPosLp.2).norm.add
    (memLp_spectralPlaneFourier hfstNegLp.1 hfstNegLp.2).norm).add
    (memLp_spectralPlaneFourier hsndPosLp.1 hsndPosLp.2).norm).add
    (memLp_spectralPlaneFourier hsndNegLp.1 hsndNegLp.2).norm
  apply hsum.mono'
  · exact ((continuous_spectralPlaneFourier hf).norm.mul (by fun_prop)).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    change ‖‖spectralPlaneFourier f p‖ * Real.exp (2 * Real.pi * α * ‖p‖)‖ ≤
      ‖spectralPlaneFourier fstPos p‖ + ‖spectralPlaneFourier fstNeg p‖ +
        ‖spectralPlaneFourier sndPos p‖ + ‖spectralPlaneFourier sndNeg p‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases norm_eq_signed_coordinate p with h | h | h | h
    · rw [h, ← norm_exp_mul, ← hfstPos]
      linarith [norm_nonneg (spectralPlaneFourier fstNeg p),
        norm_nonneg (spectralPlaneFourier sndPos p), norm_nonneg (spectralPlaneFourier sndNeg p)]
    · rw [h, ← norm_exp_mul, ← hfstNeg]
      linarith [norm_nonneg (spectralPlaneFourier fstPos p),
        norm_nonneg (spectralPlaneFourier sndPos p), norm_nonneg (spectralPlaneFourier sndNeg p)]
    · rw [h, ← norm_exp_mul, ← hsndPos]
      linarith [norm_nonneg (spectralPlaneFourier fstPos p),
        norm_nonneg (spectralPlaneFourier fstNeg p), norm_nonneg (spectralPlaneFourier sndNeg p)]
    · rw [h, ← norm_exp_mul, ← hsndNeg]
      linarith [norm_nonneg (spectralPlaneFourier fstPos p),
        norm_nonneg (spectralPlaneFourier fstNeg p), norm_nonneg (spectralPlaneFourier sndPos p)]

/-- A pointwise exponential bound gives square integrability with any strictly smaller weight. -/
theorem spectralWedgeL2_of_norm_exp_le {α β : ℝ} {g : ℝ × ℝ → ℂ} {C : ℝ}
    (hβα : β < α) (hg : AEStronglyMeasurable g volume)
    (hb : ∀ p, ‖g p‖ * Real.exp (2 * Real.pi * α * ‖p‖) ≤ C) :
    SpectralWedgeL2 (2 * Real.pi * β) g := by
  have hC : 0 ≤ C := (mul_nonneg (norm_nonneg (g 0)) (Real.exp_pos _).le).trans (hb 0)
  let a := 2 * Real.pi * (α - β)
  have ha : 0 < a := mul_pos (by positivity) (sub_pos.mpr hβα)
  apply ((memLp_polynomial_mul_exp_neg ha).const_mul C).mono'
  · exact hg.norm.mul ((show Continuous (fun p : ℝ × ℝ => Real.exp (2 * Real.pi * β * ‖p‖)) by
      fun_prop).aestronglyMeasurable)
  · refine ae_of_all _ fun p => ?_
    change ‖‖g p‖ * Real.exp (2 * Real.pi * β * ‖p‖)‖ ≤
      C * (Real.exp (-a * ‖p‖) * (1 + ‖p‖))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ‖g p‖ * Real.exp (2 * Real.pi * β * ‖p‖) =
          (‖g p‖ * Real.exp (2 * Real.pi * α * ‖p‖)) * Real.exp (-a * ‖p‖) := by
        rw [mul_assoc (‖g p‖), ← Real.exp_add]
        congr 2
        dsimp [a]
        ring
      _ ≤ C * Real.exp (-a * ‖p‖) :=
        mul_le_mul_of_nonneg_right (hb p) (Real.exp_pos _).le
      _ ≤ C * (Real.exp (-a * ‖p‖) * (1 + ‖p‖)) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg p])

/-- A positive exponential `L²` weight gives the unweighted `L¹` needed for inversion. -/
theorem integrable_of_spectralWedgeL2 {α : ℝ} (hα : 0 < α) {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (h₂ : SpectralWedgeL2 α f) : Integrable f := by
  apply (spectralWedge_majorant_integrable h₂ hα).mono' hf
  refine ae_of_all _ fun p => ?_
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg p])

end NonzeroQFT.SpectralWedge
