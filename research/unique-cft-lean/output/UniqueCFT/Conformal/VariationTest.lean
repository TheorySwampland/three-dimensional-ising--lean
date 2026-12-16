module

public import UniqueCFT.Conformal.DistributionTest
public import UniqueCFT.Field.CharacteristicCosine

/-! The inverse special conformal pullback in the time direction and the
symmetric variation of the cosine functional of a field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

/-- The inverse map has parameter −h. At a finite image the conformal
factor at the original point equals the denominator of the inverse map. -/
def timePullbackValue (Δ : ℝ) (f : RealTest) (h : ℝ) (y : Point 2) : ℝ :=
  let b : Point 2 := (-h) • Pi.single 0 (1 : ℝ)
  if 0 < specialDenom b y then
    f (specialMap b y) * specialDenom b y ^ (Δ - 3)
  else 0

open scoped Classical in
/-- Schwartz representative of the transported test. The fallback is
irrelevant near zero for compactly supported tests. -/
def timePullback (Δ : ℝ) (f : RealTest) (h : ℝ) : RealTest :=
  if hp : ∃ v : RealTest, ∀ y, v y = timePullbackValue Δ f h y then hp.choose else 0

/-- Symmetric difference quotient of the characteristic functional. -/
def cosineVariation (Δ : ℝ) (μ : FieldLaw) (f : RealTest) (h : ℝ) : ℝ :=
  (fieldCosine μ (timePullback Δ f h) - fieldCosine μ (timePullback Δ f (-h))) / (2 * h)

/-- The step size may depend on the observable. Only one vanishing
sequence is required for each compactly supported test. -/
def VanishingCosineVariation (Δ : ℝ) (μ : FieldLaw) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ∃ h : ℕ → ℝ, (∀ j, 0 < h j) ∧ Tendsto h atTop (𝓝 0) ∧
      Tendsto (fun j => cosineVariation Δ μ f (h j)) atTop (𝓝 0)

end UniqueCFT
end
