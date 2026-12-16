module

public import UniqueCFT.Observation.MixtureConditional
public import UniqueCFT.Observation.MixtureInverse

/-! Transfer the amplified second moment to either sign of a conditional
moment, with only an averaged hypothesis over the exterior data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]

private theorem rpowBound_of_fiber (ρ : Measure X) (μ : Measure E)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] (u v : X × E → ℝ)
    {a K : ℝ} (hu : Measurable u) (hp : ∀ z, 0 < u z)
    (hK : RpowBound (ρ.prod μ) v 2 K)
    (h : ∀ x, RpowBound μ (fun y => u (x, y)) a (∫ y, v (x, y) ^ (2 : ℝ) ∂μ)) :
    RpowBound (ρ.prod μ) u a K := by
  have hm : AEStronglyMeasurable (fun z => u z ^ a) (ρ.prod μ) :=
    (hu.pow_const _).aestronglyMeasurable
  have hnn (z : X × E) : 0 ≤ u z ^ a := Real.rpow_nonneg (hp z).le _
  have hi : Integrable (fun z => u z ^ a) (ρ.prod μ) := by
    refine (integrable_prod_iff hm).mpr
      ⟨Filter.Eventually.of_forall fun x => (h x).integrable, ?_⟩
    simp only [Real.norm_of_nonneg (hnn _)]
    exact hK.integrable.integral_prod_left.mono_nonneg hm.integral_prod_right'
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => hnn _)
      (Filter.Eventually.of_forall fun x => (h x).integral_le)
  refine ⟨hi, le_trans ?_ hK.integral_le⟩
  rw [integral_prod _ hi, integral_prod _ hK.integrable]
  exact integral_mono hi.integral_prod_left hK.integrable.integral_prod_left
    (fun x => (h x).integral_le)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  {Ω : Type*} [Fintype Ω]

/-- Conditional amplification leaves the exterior posterior unchanged.
The new amplitude is applied only to the fresh interior Gaussian signal. -/
theorem conditional_rpowBound_of_amplified (ρ : Measure X) [IsProbabilityMeasure ρ]
    (p : X → Ω → ℝ) (S : Ω → E)
    (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i) (h1 : ∀ x, ∑ i, p x i = 1)
    {a K : ℝ} (ha : 1 ≤ a)
    (hK : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity p (fun i => amplification a • S i)) 2 K) :
    RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p S) a K ∧
    RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p S) (-a) K := by
  let T := fun i => amplification a • S i
  have h (x : X) := rpowBound_of_amplified (p x) S (hp x) (h1 x) ha
    (K := ∫ y, density (p x) T y ^ (2 : ℝ) ∂stdGaussian E)
    ⟨by simpa only [Real.rpow_two] using integrable_density_sq (p x) T, le_rfl⟩
  have hu := measurable_conditionalDensity p S mp
  have hpos (z : X × E) : 0 < conditionalDensity p S z :=
    density_pos _ _ (hp z.1) (h1 z.1) z.2
  exact ⟨rpowBound_of_fiber ρ _ _ _ hu hpos hK (fun x => (h x).1),
    rpowBound_of_fiber ρ _ _ _ hu hpos hK (fun x => (h x).2)⟩

end UniqueCFT.Observation.Mixture
end
