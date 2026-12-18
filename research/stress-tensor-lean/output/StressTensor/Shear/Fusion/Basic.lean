module

public import StressTensor.Shear.Main
public import StressTensor.Joint.Fusion.Basic
public import StressTensor.Primary.Frame

/-! The normalized pair is compared at the round sphere enclosing its
two small cubic representatives. The projected pair, unlike a raw cube
reading, has exact covariance under every orthogonal change of frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint

abbrev epsilonPlus : Point 2 := StressTensor.Primary.Frame.plus
abbrev epsilonMinus : Point 2 := StressTensor.Primary.Frame.minus

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (D : ShellData μ)

/-- Difference of two physical opposite-point readings at the same scale. -/
def difference (x e f : Point 2) (r : ℝ) : Ambient μ :=
  D.pairVector x e r - D.pairVector x f r

/-- Unit-separation pair in the record at radius two. -/
def record (e : Point 2) : Space μ :=
  shell hs 2 (D.pairVector 0 e 1)

/-- The ambient magnetic law used here is in the variance-probe unit.
The actual normalization of the magnetic point is already built into D. -/
structure PairFrame : Prop where
  supported : ∀ x e r, radius e = 1 → 0 < r →
    shiftLp hμ (-x) (D.pairVector x e r) ∈ localSpace μ (inside (2*r))
  scale : ∀ x e r, radius e = 1 → 0 < r →
    r^(2*Δ) • shell hs (2*r) (shiftLp hμ (-x) (D.pairVector x e r)) = record hs D e
  mirror : ∀ y e, radius e = 1 →
    record hs D ((UniqueCFT.Radial.mirror y).motion e) = reflect hμ y (record hs D e)
  even : ∀ e, radius e = 1 → spin hμ (record hs D e) = record hs D e
  opposite : ∀ e, radius e = 1 → record hs D (-e) = record hs D e

/-- The native stress state and its exact cube representative. Only the
one distinguished polarization is required to have an identified energy. -/
structure StressFrame (W : Tensor → Space μ) : Prop where
  direction : Direction hμ hs (W (StressTensor.Primary.shear epsilonPlus epsilonMinus))
  mirror : ∀ y H, W (transform (householder y) H) = reflect hμ y (W H)
  image : ∀ x ρ, 0 < ρ → ∀ H,
    D.stress x ρ H = shiftLp hμ x (cube ρ (profile hs (W H) ρ))

/-- Nonzero degree-three response of the diagonal magnetic pair. -/
def Visible : Prop :=
  coordinate hs 3 2 (difference D 0 epsilonPlus epsilonMinus 1) ≠ 0

end StressTensor.Shear.Fusion
end
