module

public import StressTensor.Affine.Translation.Low
public import StressTensor.Affine.Translation.Tail
public import UniqueCFT.Observation.MixtureFactor

/-! The finite estimate uses low and high report coordinates separately.
Neither the two low signals nor their two high signals have to agree. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω B F : Type*} [Fintype Ω] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

/-- Moment estimates on one report under its own prior. -/
structure Input (p : Ω → ℝ) (S : Ω → B) (T : Ω → F) (t A J : ℝ) : Prop where
  positive : RpowBound (stdGaussian B) (density p S) 4 A
  negative : RpowBound (stdGaussian B) (density p S) (-4) A
  low : (∑ i, ∑ j, p i * p j * Real.exp (2 * ⟪S i,S j⟫)) ≤ A
  high : (∑ i, ∑ j, p i * p j * Real.exp (t * |⟪T i,T j⟫|)) ≤ J

theorem Input.excess_bound {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {S U : Ω → B} {T V : Ω → F} {δ t A J : ℝ} (hS : Input p S T t A J)
    (hU : Input p U V t A J)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t) :
    IntegralBound (Local.reportLaw p U) (fun y => excess (posterior p S y) T)
      (excessCost δ t A J) :=
  posterior_excess hp h1 hd hd' ht hU.positive hS.negative hS.low hS.high

end StressTensor.Affine.Translation
end
