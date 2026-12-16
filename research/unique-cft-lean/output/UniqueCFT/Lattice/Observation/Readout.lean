module

public import UniqueCFT.Lattice.Overlap.Local

/-!
Local readout data used in moment estimates. Each site uses its own
finite-dimensional noise space and induced lattice window. In particular
the statistic may read both old exterior records and new interior data.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real Filter Gaussian Overlap Erasure

variable {B ι E V : Type*} [MeasurableSpace B] [Fintype ι] [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A chart for the total dose and a family of local restrictions witnessing
the hypotheses of the finite-volume Gaussian comparison. -/
structure LocalReadout (ν : CriticalState) (ρ : Measure B) (J : V → V → ℝ)
    (H : B → V → ℝ) (R : ι → V) (v : ι → E) (s ε : ℝ) where
  D : Finset Site
  chart : ι → ↥D
  dose : WindowBound ν s ε chart v
  orthogonal : Signal.Orthogonal v
  κ : ι → Type*
  F : ι → Type*
  [finite : ∀ i, Fintype (κ i)]
  [normed : ∀ i, NormedAddCommGroup (F i)]
  [inner : ∀ i, InnerProductSpace ℝ (F i)]
  [dim : ∀ i, FiniteDimensional ℝ (F i)]
  [measurable : ∀ i, MeasurableSpace (F i)]
  [borel : ∀ i, BorelSpace (F i)]
  T : ι → Finset Site
  t : ∀ i, κ i → ↥(T i)
  center : ∀ i, κ i
  w : ∀ i, κ i → F i
  localDose : ∀ i, WindowBound ν s ε (t i) (w i)
  localOrthogonal : ∀ i, Signal.Orthogonal (w i)
  density : ∀ i, F i → ℝ
  projection : ∀ i, B × E → F i
  normalized : ∀ i, IsDensity (stdGaussian (F i)) (density i)
  second : ∀ i, RpowBound (stdGaussian (F i)) (density i) 2 (√2)
  law : ∀ i, MeasurePreserving (projection i) (ρ.prod (stdGaussian E))
    (densityMeasure (stdGaussian (F i)) (density i))
  embed : ∀ i, ↥(T i) ↪ V
  window : ∀ i, WindowEmbedding J (embed i) (t i (center i)) ⌊s⌋₊
  site : ∀ i, embed i (t i (center i)) = R i
  agree : ∀ i, ∀ᵐ z ∂ρ.prod (stdGaussian E), ∀ j,
    latticeRadius (j.val - (t i (center i)).val) < ⌊s⌋₊ →
    (H z.1 + field R v z.2) (embed i j) = field (t i) (w i) (projection i z) j

/-- The loss from the local approximation and change of observation law. -/
def momentCost (p A : ℝ) : ℝ := exp (π ^ 2 / 4 * p ^ 2 * A) * √2

namespace LocalReadout

variable {ν : CriticalState} {ρ : Measure B} {J : V → V → ℝ}
  {H : B → V → ℝ} {R : ι → V} {v : ι → E} {s ε p A : ℝ}
  (d : LocalReadout ν ρ J H R v s ε)

/-- A terminal can be pinned without altering the local comparisons. -/
def Avoids (x : V) : Prop :=
  ∀ i j, latticeRadius (j.val - (d.t i (d.center i)).val) < ⌊s⌋₊ → d.embed i j ≠ x

attribute [local instance] finite normed inner dim measurable borel

variable [IsProbabilityMeasure ρ]

theorem terminal (hp : 1 ≤ p) (hε : ε ≤ 1) (hsmall : 4 * ε ≤ gradientThreshold p)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (hs : 1 ≤ s)
    (mH : ∀ j, Measurable (fun b => H b j)) (x : V) (hx : d.Avoids x) (b : Bool) :
    let P := Mixture.conditionalDensity (fun z => pinnedLaw J (H z) x b)
      (Signal.linear v (spin R))
    RpowBound (ρ.prod (stdGaussian E)) P p (momentCost p A) ∧
    RpowBound (ρ.prod (stdGaussian E)) P (-p) (momentCost p A) :=
  d.dose.terminal_moments d.orthogonal hp hε hsmall hA hArm hs J x b H mH R
    d.T d.t d.center d.w d.localDose d.localOrthogonal d.density d.projection
    d.normalized d.second d.law d.embed d.window d.site hx d.agree

include d in
theorem real_field (hp : 1 ≤ p) (hε : ε ≤ 1) (hsmall : 4 * ε ≤ gradientThreshold p)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (hs : 1 ≤ s)
    {Q : B → (V → Bool) → ℝ} (mQ : ∀ σ, Measurable (fun b => Q b σ))
    (hQ : ∀ b, Q b = prior J (H b)) :
    let P := Mixture.conditionalDensity Q (Signal.linear v (spin R))
    RpowBound (ρ.prod (stdGaussian E)) P p (momentCost p A) ∧
    RpowBound (ρ.prod (stdGaussian E)) P (-p) (momentCost p A) :=
  d.dose.real_field_moments d.orthogonal hp hε hsmall hA hArm hs J H mQ hQ R
    d.T d.t d.center d.w d.localDose d.localOrthogonal d.density d.projection
    d.normalized d.second d.law d.embed d.window d.site d.agree

end LocalReadout

end UniqueCFT.Observation.Gibbs
end
