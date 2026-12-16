module

public import UniqueCFT.Lattice.Even.Readout
public import UniqueCFT.Lattice.Even.WickIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! Fubini for any finite product of sampled spin readouts. Each factor
can use its own measurable sampler at the same mesh and its own bounded
test weight, on the original common spin configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {a B : ℝ} {k : ℕ} (ν : CriticalState) (p : NormalizationTest)
    (P : Fin k → Grid a) (R : ℝ) (f : Fin k → Point 2 → ℝ)

private def jointReadout (σ : SpinConfiguration) (x : Config 2 k) : ℝ :=
  ∏ i, (normalization ν p a)⁻¹ * (f i (x i) * spinValue σ ((P i).site (x i)))

private theorem integrable_jointReadout (hm : ∀ i, Measurable (f i))
    (hb : ∀ i x, |f i x| ≤ B) :
    Integrable (Function.uncurry (jointReadout ν p P f))
      (ν.val.toMeasure.prod (configurationVolume R k)) := by
  have hme : Measurable (Function.uncurry (jointReadout ν p P f)) := by
    unfold Function.uncurry jointReadout
    refine Finset.measurable_prod _ fun i _ => ?_
    have hx : Measurable (fun z : SpinConfiguration × Config 2 k => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact measurable_const.mul (((hm i).comp hx).mul
      (spin_measurable.comp (measurable_fst.prodMk ((P i).measurable.comp hx))))
  refine (integrable_const (∏ _ : Fin k, |(normalization ν p a)⁻¹| * B)).mono'
    hme.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Function.uncurry, jointReadout, Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_mul, abs_mul, abs_spin, mul_one]
  exact mul_le_mul_of_nonneg_left (hb i _) (abs_nonneg _)

private theorem integral_jointReadout (x : Config 2 k) :
    (∫ σ, jointReadout ν p P f σ x ∂ν.val.toMeasure) =
      (∏ i, f i (x i)) * spinMomentDensity ν p a (fun i => (P i).site (x i)) := by
  simp only [jointReadout, Finset.prod_mul_distrib, Fin.prod_const, integral_const_mul,
    spinMomentDensity, div_eq_mul_inv, inv_pow]
  ring

private theorem prod_readout (σ : SpinConfiguration) :
    (∏ i, readout ν p (P i) R (f i) σ) =
      ∫ x, jointReadout ν p P f σ x ∂configurationVolume R k := by
  unfold jointReadout configurationVolume
  rw [integral_fintype_prod_eq_prod
    (μ := fun _ : Fin k => localVolume R)
    (fun i x => (normalization ν p a)⁻¹ * (f i x * spinValue σ ((P i).site x)))]
  simp only [integral_const_mul, readout]

theorem integrable_readout_prod (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ B) :
    Integrable (fun σ => ∏ i, readout ν p (P i) R (f i) σ) ν.val.toMeasure := by
  simpa only [Function.uncurry, ← prod_readout] using
    (integrable_jointReadout ν p P R f hm hb).integral_prod_left

theorem integrable_readout_density (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ B) :
    Integrable (fun x : Config 2 k => (∏ i, f i (x i)) *
      spinMomentDensity ν p a (fun i => (P i).site (x i))) (configurationVolume R k) := by
  simpa only [Function.uncurry, integral_jointReadout] using
    (integrable_jointReadout ν p P R f hm hb).integral_prod_right

/-- Exact equality between a spin average and its continuum-coordinate
integral, including coincident lattice sites and the empty product. -/
theorem integral_readout_prod (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ B) :
    (∫ σ, ∏ i, readout ν p (P i) R (f i) σ ∂ν.val.toMeasure) =
      ∫ x : Config 2 k, (∏ i, f i (x i)) *
        spinMomentDensity ν p a (fun i => (P i).site (x i)) ∂configurationVolume R k := by
  simp_rw [prod_readout]
  rw [integral_integral_swap (integrable_jointReadout ν p P R f hm hb)]
  simp_rw [integral_jointReadout]

end UniqueCFT.Sampling
end
