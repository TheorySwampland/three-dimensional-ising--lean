module

public import UniqueCFT.Observation.GaussianSplit
public import UniqueCFT.Observation.MixtureConditional
public import UniqueCFT.Observation.MixturePosterior

/-! Exact conditioning on exterior Gaussian data. The law of the exterior
projection is a mixture with the projected signal. The remaining noise is
weighted by the mixture with the exterior posterior as its new prior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Gaussian

variable {Ω : Type*} [Fintype Ω] {E B F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Project a signal to the coordinates of the exterior record. -/
def exterior (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (S : Ω → E) (i : Ω) : B :=
  (Gaussian.split L (S i)).1

/-- Project a signal to the coordinates of the interior record. -/
def interiorSignal (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (S : Ω → E) (i : Ω) : F :=
  (Gaussian.split L (S i)).2

/-- The likelihood of fresh interior data conditioned on the exterior data. -/
def interiorDensity (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S : Ω → E) : B × F → ℝ :=
  conditionalDensity (posterior p (exterior L S)) (interiorSignal L S)

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S : Ω → E)
  (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)

include hp hp1 in
theorem density_factor (y : E) :
    density p S y = density p (exterior L S) (Gaussian.split L y).1 *
      interiorDensity L p S (Gaussian.split L y) := by
  let b := (Gaussian.split L y).1
  have hd := (density_pos p (exterior L S) hp hp1 b).ne'
  unfold interiorDensity conditionalDensity
  change (∑ i, p i * kernel (S i) y) = density p (exterior L S) b *
    (∑ i, posterior p (exterior L S) b i * kernel (interiorSignal L S i) (Gaussian.split L y).2)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kernel_split L, ← mul_assoc, ← mul_assoc (density _ _ _), mul_comm (density _ _ _), posterior_mul_density _ _ _ hd]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace F] [BorelSpace F]

theorem measurable_posterior (i : Ω) : Measurable fun y => posterior p S y i :=
  (measurable_const.mul (continuous_kernel (S i)).measurable).div (continuous_density p S).measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurable_interiorDensity : Measurable (interiorDensity L p S) :=
  measurable_conditionalDensity _ _ (measurable_posterior p (exterior L S))

variable [FiniteDimensional ℝ F]

/-- Forgetting fresh interior data recovers exactly the original exterior law. -/
theorem measurePreserving_fst_conditionalDensity {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (q : X → Ω → ℝ) (T : Ω → F)
    (mq : ∀ i, Measurable fun x => q x i) (hq : ∀ x i, 0 ≤ q x i)
    (hq1 : ∀ x, ∑ i, q x i = 1) :
    MeasurePreserving Prod.fst
      (densityMeasure (ρ.prod (stdGaussian F)) (conditionalDensity q T)) ρ := by
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  have h (x : X) :
      (∫⁻ y, ENNReal.ofReal (conditionalDensity q T (x, y)) ∂stdGaussian F) = 1 := by
    have hd := isDensity (q x) T (hq x) (hq1 x)
    unfold conditionalDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hd.integrable
      (hd.positive.mono fun _ h => h.le), hd.integral_eq_one, ENNReal.ofReal_one]
  rw [Measure.map_apply measurable_fst hs, densityMeasure,
    withDensity_apply _ (measurable_fst hs),
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set F) by ext z; simp,
    setLIntegral_prod _ (measurable_conditionalDensity q T mq).ennreal_ofReal.aemeasurable,
    Measure.restrict_univ]
  simp only [h, setLIntegral_one]

include hp hp1

omit [MeasurableSpace E] [BorelSpace E] in
theorem isDensity_interiorDensity (ρ : Measure B) [IsProbabilityMeasure ρ] :
    IsDensity (ρ.prod (stdGaussian F)) (interiorDensity L p S) :=
  isDensity_conditionalDensity ρ _ _ (measurable_posterior p (exterior L S))
    (posterior_nonneg p (exterior L S) hp hp1) (sum_posterior p (exterior L S) hp hp1)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]

theorem measurePreserving_split :
    MeasurePreserving (Gaussian.split L) (densityMeasure (stdGaussian E) (density p S))
      (densityMeasure ((densityMeasure (stdGaussian B) (density p (exterior L S))).prod
        (stdGaussian F)) (interiorDensity L p S)) :=
  measurePreserving_densityMeasure_prod (Gaussian.measurePreserving_split L)
    (isDensity p _ hp hp1) (measurable_interiorDensity L p S).aemeasurable
    (Filter.Eventually.of_forall (density_factor L p S hp hp1))

theorem measurePreserving_exterior :
    MeasurePreserving (fun y => (Gaussian.split L y).1)
      (densityMeasure (stdGaussian E) (density p S))
      (densityMeasure (stdGaussian B) (density p (exterior L S))) := by
  have := (isDensity p (exterior L S) hp hp1).isProbabilityMeasure
  exact (measurePreserving_fst_conditionalDensity _ _ _
    (measurable_posterior p (exterior L S)) (posterior_nonneg p (exterior L S) hp hp1)
    (sum_posterior p (exterior L S) hp hp1)).comp (measurePreserving_split L p S hp hp1)

end UniqueCFT.Observation.Mixture
end
