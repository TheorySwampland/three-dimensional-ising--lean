module

public import UniqueCFT.Observation.InverseMomentSignal
public import UniqueCFT.Observation.ConcentrationTransfer

/-!
A localization criterion for positive and inverse density moments with
external observations. A different projection, local reference measure,
density, and approximating statistic may be used at every site. No
representation of the entire external law by a bounded density is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory Mixture Gaussian Real Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω ι : Type*} [Fintype ι] [Fintype Ω]
  {v : ι → E} (σ : ι → Ω → ℝ)

variable {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
  {Q : B → Ω → ℝ} {p K D C : ℝ}

/-- Two-sided local moments. The first two observations are taken under
each site's reference law, and the approximation error under the actual
external law times independent fresh noise. -/
theorem Orthogonal.moments_of_localization (hv : Orthogonal v)
    (hQ : ∀ i, Measurable (fun b => Q b i))
    (hq : ∀ b i, 0 ≤ Q b i) (h1 : ∀ b, ∑ i, Q b i = 1)
    (hp : 1 ≤ p) (hK : 1 ≤ K) (hC : 0 ≤ C)
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (Γ : ∀ i, Measure (X i)) (u f : ∀ i, X i → ℝ) (Y : ∀ i, B × E → X i)
    (hu : ∀ i, IsDensity (Γ i) (u i))
    (h2 : ∀ i, RpowBound (Γ i) (u i) 2 K)
    (hf : ∀ i, SquareExpBound (Γ i) (f i) (4 * squareScale p (fun j => ‖v j‖ ^ 2)) K)
    (hY : ∀ i, MeasurePreserving (Y i) (ν.prod (stdGaussian E)) (densityMeasure (Γ i) (u i)))
    (hd : ∀ i, ∀ᵐ z ∂ν.prod (stdGaussian E),
      (mean (Q z.1) (linear v σ) (σ i) z.2 - f i (Y i z)) ^ 2 ≤ D)
    (hD : 2 * squareScale p (fun j => ‖v j‖ ^ 2) * D ≤ C) :
    RpowBound (ν.prod (stdGaussian E)) (fun z => density (Q z.1) (linear v σ) z.2) p (exp C * K) ∧
    RpowBound (ν.prod (stdGaussian E)) (fun z => density (Q z.1) (linear v σ) z.2) (-p)
      (exp C * K) := by
  refine hv.moments_of_local_mean σ hQ hq h1 hp
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hC) hK) (fun i => ?_)
  exact ((hf i).localize (hu i) (h2 i) (hY i) (squareScale_nonneg _ (fun _ => sq_nonneg _))
    (measurable_local_mean _ _ hQ).aemeasurable (hd i)).mono
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD) (zero_le_one.trans hK))

end UniqueCFT.Observation.Signal
end
