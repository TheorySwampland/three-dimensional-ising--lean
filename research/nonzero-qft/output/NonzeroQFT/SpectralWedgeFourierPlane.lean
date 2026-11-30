module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier transform on a coordinate plane

The coordinate integral agrees with the Euclidean Fourier transform. Fubini lifts
Fourier multiplier identities on one-dimensional slices to the full plane.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace NonzeroQFT

/-- The two-dimensional Fourier integral with product Lebesgue measure. -/
def spectralPlaneFourier (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ x : ℝ × ℝ, (Real.fourierChar (-(x.1 * p.1 + x.2 * p.2)) : ℂ) * f x

/-- The standard coordinate map from the Euclidean plane to the product of two real lines. -/
def spectralPlaneCoordinates : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem continuous_spectralPlaneCoordinates : Continuous spectralPlaneCoordinates :=
  ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow).continuous

theorem continuous_spectralPlaneCoordinates_symm : Continuous spectralPlaneCoordinates.symm :=
  ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow).symm.continuous

theorem measurePreserving_spectralPlaneCoordinates :
    MeasurePreserving spectralPlaneCoordinates volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- The Euclidean inner product in the two real coordinates. -/
theorem spectralPlaneCoordinates_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ =
      (spectralPlaneCoordinates x).1 * (spectralPlaneCoordinates y).1 +
      (spectralPlaneCoordinates x).2 * (spectralPlaneCoordinates y).2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
  rfl

/-- Coordinate and Euclidean Fourier integrals agree at corresponding frequencies. -/
theorem spectralPlaneFourier_eq_fourier_euclidean (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    spectralPlaneFourier f p =
      𝓕 (fun x => f (spectralPlaneCoordinates x)) (spectralPlaneCoordinates.symm p) := by
  rw [spectralPlaneFourier, Real.fourier_eq]
  rw [← measurePreserving_spectralPlaneCoordinates.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, spectralPlaneCoordinates_inner,
    MeasurableEquiv.apply_symm_apply]

private theorem integrable_spectralPlaneFourierKernel {f : ℝ × ℝ → ℂ}
    (hf : Integrable f) (p : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ => (Real.fourierChar (-(x.1 * p.1 + x.2 * p.2)) : ℂ) * f x) := by
  have hphase : Continuous (fun x : ℝ × ℝ => Real.fourierChar (-(x.1 * p.1 + x.2 * p.2))) :=
    Real.continuous_fourierChar.comp
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).neg
  have hmeas := hphase.aestronglyMeasurable.fun_smul hf.aestronglyMeasurable
  have hkernel : Integrable (fun x : ℝ × ℝ => Real.fourierChar (-(x.1 * p.1 + x.2 * p.2)) • f x) := by
    apply (integrable_norm_iff hmeas).mp
    simpa only [Circle.norm_smul] using hf.norm
  simpa only [Circle.smul_def, smul_eq_mul] using hkernel

private theorem spectralPlaneKernel_factor (x y p q : ℝ) :
    (Real.fourierChar (-(x * p + y * q)) : ℂ) =
      (Real.fourierChar (-(x * p)) : ℂ) * (Real.fourierChar (-(y * q)) : ℂ) := by
  rw [neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- First transform the slices in the first coordinate. -/
theorem spectralPlaneFourier_fst {f : ℝ × ℝ → ℂ} (hf : Integrable f) (p : ℝ × ℝ) :
    spectralPlaneFourier f p =
      ∫ y : ℝ, (Real.fourierChar (-(y * p.2)) : ℂ) * 𝓕 (fun x : ℝ => f (x, y)) p.1 := by
  refine (integral_prod_symm _ (integrable_spectralPlaneFourierKernel hf p)).trans ?_
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [Real.fourier_real_eq, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [spectralPlaneKernel_factor, Circle.smul_def, smul_eq_mul]
  ac_rfl

/-- First transform the slices in the second coordinate. -/
theorem spectralPlaneFourier_snd {f : ℝ × ℝ → ℂ} (hf : Integrable f) (p : ℝ × ℝ) :
    spectralPlaneFourier f p =
      ∫ x : ℝ, (Real.fourierChar (-(x * p.1)) : ℂ) * 𝓕 (fun y : ℝ => f (x, y)) p.2 := by
  refine (integral_prod _ (integrable_spectralPlaneFourierKernel hf p)).trans ?_
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [Real.fourier_real_eq, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [spectralPlaneKernel_factor, Circle.smul_def, smul_eq_mul, mul_assoc]

/-- A common Fourier multiplier for almost every first-coordinate slice acts on the plane. -/
theorem spectralPlaneFourier_mul_fst {f g : ℝ × ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (m : ℝ → ℂ) (p : ℝ × ℝ)
    (h : ∀ᵐ y : ℝ, 𝓕 (fun x : ℝ => g (x, y)) p.1 = m p.1 * 𝓕 (fun x : ℝ => f (x, y)) p.1) :
    spectralPlaneFourier g p = m p.1 * spectralPlaneFourier f p := by
  rw [spectralPlaneFourier_fst hg, spectralPlaneFourier_fst hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy, mul_left_comm]

/-- A common Fourier multiplier for almost every second-coordinate slice acts on the plane. -/
theorem spectralPlaneFourier_mul_snd {f g : ℝ × ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (m : ℝ → ℂ) (p : ℝ × ℝ)
    (h : ∀ᵐ x : ℝ, 𝓕 (fun y : ℝ => g (x, y)) p.2 = m p.2 * 𝓕 (fun y : ℝ => f (x, y)) p.2) :
    spectralPlaneFourier g p = m p.2 * spectralPlaneFourier f p := by
  rw [spectralPlaneFourier_snd hg, spectralPlaneFourier_snd hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, mul_left_comm]

end NonzeroQFT
