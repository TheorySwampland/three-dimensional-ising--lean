module

public import StressTensor.Affine.Norm.Basic
public import UniqueCFT.Lattice.Overlap.Input

/-! Uniform estimates for a local observation added to a mismatched model.
The two masks may disagree on every exterior site. The small observation
may overlap the entire exterior mask. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter ProbabilityTheory UniqueCFT.Overlap UniqueCFT.Observation
open UniqueCFT.Observation.Mixture

/-- The test radius can be any real number between one and the nominal scale. -/
def SmallDose (ν : CriticalState) (d L c K : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ (D : Finset Site) (b : Site → ℝ),
    (∀ i, b i ^ 2 ≤ d / varianceScale ν s) →
    ∀ (B T : Finset ↥D) (k : ℝ), 1 ≤ k → k ≤ s →
      ∀ (x : Site) (b' : Site → ℝ), (∀ i, b' i ^ 2 ≤ c / varianceScale ν k) →
      (∀ i, b' i ≠ 0 → (latticeRadius (i - x) : ℝ) ≤ L * k) →
      RpowBound ((Norm.outerLaw ν D b B T).prod (stdGaussian (Space D)))
        (conditionalDensity (Norm.outerPrior ν D b B) (signal D b')) 2 K

/-- Two moments taken under the same product reference, including the
physical mask inside the patch in the first likelihood. -/
def MaskMoments (ν : CriticalState) (d δ K : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ (D : Finset Site) (b : Site → ℝ),
    (∀ i, b i ^ 2 ≤ d / varianceScale ν s) →
    ∀ l : ℝ, 0 < l → l ≤ δ → 1 ≤ l * s → ∀ (x : Site) (T : Finset ↥D),
    let B := Norm.patch D s l x
    let ρ := (Norm.outerLaw ν D b B T).prod (stdGaussian (Space D))
    let Q := conditionalDensity
      (posterior (prior ν D) (fun ω => select B 0 (select T (signal D b ω) 0)))
      (fun ω => select B (select T (signal D b ω) 0) 0)
    let P := conditionalDensity (Norm.outerPrior ν D b B) (Norm.innerSignal D b B)
    RpowBound ρ Q 4 K ∧ RpowBound ρ P (-8) K

end StressTensor.Affine.Posterior
end
