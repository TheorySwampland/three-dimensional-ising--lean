module

public import UniqueCFT.Lattice.Overlap.Terminal
public import UniqueCFT.Lattice.Observation.Local
public import UniqueCFT.Lattice.Observation.Pinned

/-! Density moments for a readout of an arbitrary finite ferromagnet with
ordinary embedded lattice windows. The input and model may have different
observation spaces and different local lattice domains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real Gaussian Overlap Erasure
open scoped Classical RealInnerProductSpace

variable {D : Finset Site} {ι V E B : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B]
    {ρ : Measure B} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {s ε p A : ℝ} {r : ι → ↥D} {v : ι → E}

/-- A pinned terminal may use either sign. The only field comparison
required of the local data is exact agreement on the strict interiors.
The auxiliary lattice chart r controls the total observation weight. -/
theorem WindowBound.terminal_moments (h : WindowBound ν s ε r v)
    (hv : Signal.Orthogonal v) (hp : 1 ≤ p) (hε : ε ≤ 1)
    (hsmall : 4 * ε ≤ gradientThreshold p) (hA : 0 ≤ A)
    (hArm : ArmError ν A) (hs : 1 ≤ s)
    (J : V → V → ℝ) (o : V) (a : Bool) (H : B → V → ℝ)
    (mH : ∀ j, Measurable (fun b => H b j)) (R : ι → V)
    {κ F : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (T : ι → Finset Site) (t : ∀ i, κ i → ↥(T i)) (c : ∀ i, κ i) (w : ∀ i, κ i → F i)
    (ht : ∀ i, WindowBound ν s ε (t i) (w i)) (hw : ∀ i, Signal.Orthogonal (w i))
    (u : ∀ i, F i → ℝ) (Y : ∀ i, B × E → F i)
    (hu : ∀ i, IsDensity (stdGaussian (F i)) (u i))
    (h₂ : ∀ i, RpowBound (stdGaussian (F i)) (u i) 2 (√2))
    (hY : ∀ i, MeasurePreserving (Y i) (ρ.prod (stdGaussian E))
      (densityMeasure (stdGaussian (F i)) (u i)))
    (e : ∀ i, ↥(T i) ↪ V)
    (he : ∀ i, WindowEmbedding J (e i) (t i (c i)) ⌊s⌋₊)
    (hx : ∀ i, e i (t i (c i)) = R i)
    (ho : ∀ i j, latticeRadius (j.val - (t i (c i)).val) < ⌊s⌋₊ → e i j ≠ o)
    (hagree : ∀ i, ∀ᵐ z ∂ρ.prod (stdGaussian E), ∀ j,
      latticeRadius (j.val - (t i (c i)).val) < ⌊s⌋₊ →
      (H z.1 + field R v z.2) (e i j) = field (t i) (w i) (Y i z) j) :
    let K := exp (π ^ 2 / 4 * p ^ 2 * A) * √2
    let P := fun z : B × E => Mixture.density (pinnedLaw J (H z.1) o a)
      (Signal.linear v (spin R)) z.2
    RpowBound (ρ.prod (stdGaussian E)) P p K ∧
    RpowBound (ρ.prod (stdGaussian E)) P (-p) K := by
  apply h.localized_moments hv hp hε hsmall hA (spin R)
    (Q := fun b => pinnedLaw J (H b) o a) (measurable_pinnedLaw J o mH a)
    (fun b => pinnedLaw_nonneg J (H b) o a) (fun b => pinnedLaw_sum J (H b) o a)
    T t c w ht hw u Y hu h₂ hY
  intro i
  filter_upwards [hagree i] with z hz
  have hbound := (he i).pinned_posterior_error hArm hs hv (hw i) hz o a (ho i)
  rw [hx i] at hbound
  exact hbound

/-- In the absence of terminal pins, the prior may be any measurable
family of Gibbs weights with a fixed coupling and varying real fields. -/
theorem WindowBound.real_field_moments (h : WindowBound ν s ε r v)
    (hv : Signal.Orthogonal v) (hp : 1 ≤ p) (hε : ε ≤ 1)
    (hsmall : 4 * ε ≤ gradientThreshold p) (hA : 0 ≤ A)
    (hArm : ArmError ν A) (hs : 1 ≤ s)
    (J : V → V → ℝ) (H : B → V → ℝ)
    {Q : B → (V → Bool) → ℝ} (mQ : ∀ σ, Measurable (fun b => Q b σ))
    (hQ : ∀ b, Q b = prior J (H b)) (R : ι → V)
    {κ F : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (T : ι → Finset Site) (t : ∀ i, κ i → ↥(T i)) (c : ∀ i, κ i) (w : ∀ i, κ i → F i)
    (ht : ∀ i, WindowBound ν s ε (t i) (w i)) (hw : ∀ i, Signal.Orthogonal (w i))
    (u : ∀ i, F i → ℝ) (Y : ∀ i, B × E → F i)
    (hu : ∀ i, IsDensity (stdGaussian (F i)) (u i))
    (h₂ : ∀ i, RpowBound (stdGaussian (F i)) (u i) 2 (√2))
    (hY : ∀ i, MeasurePreserving (Y i) (ρ.prod (stdGaussian E))
      (densityMeasure (stdGaussian (F i)) (u i)))
    (e : ∀ i, ↥(T i) ↪ V)
    (he : ∀ i, WindowEmbedding J (e i) (t i (c i)) ⌊s⌋₊)
    (hx : ∀ i, e i (t i (c i)) = R i)
    (hagree : ∀ i, ∀ᵐ z ∂ρ.prod (stdGaussian E), ∀ j,
      latticeRadius (j.val - (t i (c i)).val) < ⌊s⌋₊ →
      (H z.1 + field R v z.2) (e i j) = field (t i) (w i) (Y i z) j) :
    let K := exp (π ^ 2 / 4 * p ^ 2 * A) * √2
    let P := fun z : B × E => Mixture.density (Q z.1)
      (Signal.linear v (spin R)) z.2
    RpowBound (ρ.prod (stdGaussian E)) P p K ∧
    RpowBound (ρ.prod (stdGaussian E)) P (-p) K := by
  have h₀ (b : B) (σ) : 0 ≤ Q b σ := by
    rw [hQ b]
    exact prior_nonneg _ _ _
  have h₁ (b : B) : ∑ σ, Q b σ = 1 := by
    rw [hQ b]
    exact prior_sum _ _
  apply h.localized_moments hv hp hε hsmall hA (spin R) mQ h₀ h₁
    T t c w ht hw u Y hu h₂ hY
  intro i
  filter_upwards [hagree i] with z hz
  have hbound := (he i).posterior_error hArm hs hv (hw i) hz
  rw [hx i] at hbound
  rw [hQ z.1]
  exact hbound

end UniqueCFT.Observation.Gibbs
end
