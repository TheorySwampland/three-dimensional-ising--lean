module

public import UniqueCFT.Lattice.Observation.Window
public import UniqueCFT.Observation.InverseMomentLocal

/-!
Local density moments with an external record. The target model can have
any measurable family of priors. Only the individual reference boxes must
be ordinary free Ising boxes. The input and model coordinate systems may
differ.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real IsingI
open scoped Classical RealInnerProductSpace

variable {D : Finset Site} {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Gaussian Overlap

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ν : CriticalState} {s ε p A : ℝ} {r : ι → ↥D} {v : ι → E}
  {Ω B : Type*} [Fintype Ω] [MeasurableSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ]

/-- Given a comparison with truncated magnetizations and local second moments
of the input densities, obtain uniform positive and negative moments of the
target density under the actual external law times independent local noise. -/
theorem WindowBound.localized_moments (h : WindowBound ν s ε r v)
    (hv : Signal.Orthogonal v) (hp : 1 ≤ p) (hε : ε ≤ 1)
    (hsmall : 4 * ε ≤ gradientThreshold p) (hA : 0 ≤ A)
    (σ : ι → Ω → ℝ) {Q : B → Ω → ℝ}
    (hQ : ∀ i, Measurable (fun b => Q b i))
    (hq : ∀ b i, 0 ≤ Q b i) (h1 : ∀ b, ∑ i, Q b i = 1)
    {κ F : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (T : ι → Finset Site) (t : ∀ i, κ i → ↥(T i)) (c : ∀ i, κ i) (w : ∀ i, κ i → F i)
    (ht : ∀ i, WindowBound ν s ε (t i) (w i)) (hw : ∀ i, Signal.Orthogonal (w i))
    (u : ∀ i, F i → ℝ) (Y : ∀ i, B × E → F i)
    (hu : ∀ i, IsDensity (stdGaussian (F i)) (u i))
    (h2 : ∀ i, RpowBound (stdGaussian (F i)) (u i) 2 (√2))
    (hY : ∀ i, MeasurePreserving (Y i) (ρ.prod (stdGaussian E))
      (densityMeasure (stdGaussian (F i)) (u i)))
    (hd : ∀ i, ∀ᵐ z ∂ρ.prod (stdGaussian E),
      (Mixture.mean (Q z.1) (Signal.linear v σ) (σ i) z.2 -
        Mixture.mean (gridPrior (T i)) (Signal.linear (w i) (spin (t i)))
          (spin (t i) (c i)) (Y i z)) ^ 2 ≤ A * axialCorrelation ν ⌊s⌋₊) :
    let K := exp (π ^ 2 / 4 * p ^ 2 * A) * √2
    let P := fun z : B × E => Mixture.density (Q z.1) (Signal.linear v σ) z.2
    RpowBound (ρ.prod (stdGaussian E)) P p K ∧
    RpowBound (ρ.prod (stdGaussian E)) P (-p) K := by
  exact hv.moments_of_localization σ hQ hq h1 hp
    ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)) (by positivity)
    (fun i => stdGaussian (F i)) u
    (fun i => Mixture.mean (gridPrior (T i)) (Signal.linear (w i) (spin (t i)))
      (spin (t i) (c i))) Y hu h2
    (fun i => h.truncated (ht i) (hw i) hp hε hsmall (c i)) hY hd (h.error p hA hε)

end UniqueCFT.Observation.Gibbs
end
