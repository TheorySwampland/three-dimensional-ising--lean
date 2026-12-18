module

public import StressTensor.Route.Polynomial.Regular.Seed

/-! Jensen's inequality with the two-slot seed as a probability density.
The bound on the sampled observable may depend on the lattice spacing. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory UniqueCFT.Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Shift → Ω → ℝ} {B ε : ℝ} {u : Shift → ℝ}

theorem seed_integrable (r : Seed) (hu : Measurable u) (hb : ∀ e, |u e| ≤ B) :
    Integrable (fun e => seedWeight r e * u e) (configurationVolume 1 2) := by
  refine Integrable.of_bound ((seedWeight_measurable r).mul hu).aestronglyMeasurable
    (‖r.test.toBoundedContinuousFunction‖ ^ 2 * B) (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (seedWeight_bound _ _) (hb _) (abs_nonneg _) (sq_nonneg _)

theorem seed_average_shift (r : Seed) (hu : Measurable u) (hb : ∀ e, |u e| ≤ B) (v : ℝ) :
    (∫ e, seedWeight r e * (u e - v) ∂configurationVolume 1 2) =
      (∫ e, seedWeight r e * u e ∂configurationVolume 1 2) - v := by
  simp_rw [mul_sub]
  rw [integral_sub (seed_integrable r hu hb) ((seedWeight_integrable r).mul_const v),
    integral_mul_const,seedWeight_mass,one_mul]

theorem seed_sq (r : Seed) (hu : Measurable u) (hb : ∀ e, |u e| ≤ B) :
    (∫ e, seedWeight r e * u e ∂configurationVolume 1 2)^2 ≤
      ∫ e, seedWeight r e * (u e)^2 ∂configurationVolume 1 2 := by
  let m := ∫ e, seedWeight r e * u e ∂configurationVolume 1 2
  have hi := (seed_integrable r hu hb).const_mul (2*m)
  have hj := (seedWeight_integrable r).mul_const (m^2)
  have hk := seed_integrable r (hu.pow_const 2)
    (fun e => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb e) 2)
  calc
    _ = (∫ e, (2*m) * (seedWeight r e * u e) - seedWeight r e * m^2
        ∂configurationVolume 1 2) := by
      rw [integral_sub hi hj,integral_const_mul,integral_mul_const,seedWeight_mass]
      change m^2 = 2*m*m - 1*m^2
      ring
    _ ≤ _ := by
      apply integral_mono_ae (hi.sub hj) hk
      refine Eventually.of_forall fun e => ?_
      dsimp
      nlinarith [mul_nonneg (seedWeight_nonneg r e) (sq_nonneg (u e - m))]

theorem seed_averaged_sq (r : Seed) (hm : Measurable (Function.uncurry F))
    (hb : ∀ e ω, |F e ω| ≤ B)
    (he : ∀ᵐ e ∂configurationVolume 1 2, (∫ ω, F e ω ^ 2 ∂P) ≤ ε) :
    (∫ ω, (∫ e, seedWeight r e * F e ω ∂configurationVolume 1 2)^2 ∂P) ≤ ε := by
  have hi : Integrable (fun z : Shift × Ω => seedWeight r z.1 * (F z.1 z.2)^2)
      ((configurationVolume 1 2).prod P) := by
    refine Integrable.of_bound
      (((seedWeight_measurable r).comp measurable_fst).mul (hm.pow_const 2)).aestronglyMeasurable
      (‖r.test.toBoundedContinuousFunction‖ ^ 2 * B^2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul (seedWeight_bound _ _) (pow_le_pow_left₀ (abs_nonneg _) (hb _ _) 2)
      (sq_nonneg _) (sq_nonneg _)
  have hs (ω : Ω) := seed_sq r (hm.comp (measurable_id.prodMk (measurable_const (a := ω))))
    (fun e => hb e ω)
  have hj : AEStronglyMeasurable
      (fun ω => (∫ e, seedWeight r e * F e ω ∂configurationVolume 1 2)^2) P :=
    ((((seedWeight_measurable r).comp measurable_fst).mul hm).stronglyMeasurable.integral_prod_left'
      (μ := configurationVolume 1 2)).measurable.pow_const 2 |>.aestronglyMeasurable
  refine (integral_mono_ae (hi.integral_prod_right.mono' hj ?_)
    hi.integral_prod_right (Eventually.of_forall hs)).trans ?_
  · refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hs ω
  dsimp only
  rw [← integral_integral_swap (f := fun e ω => seedWeight r e * F e ω ^ 2) hi]
  have hn : (∫ e, seedWeight r e * ε ∂configurationVolume 1 2) = ε := by
    rw [integral_mul_const,seedWeight_mass,one_mul]
  refine (integral_mono_ae hi.integral_prod_left ((seedWeight_integrable r).mul_const ε) ?_).trans_eq hn
  filter_upwards [he] with e h
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (seedWeight_nonneg _ _)

end StressTensor.Orbit
end
