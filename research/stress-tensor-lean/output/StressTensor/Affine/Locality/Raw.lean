module

public import StressTensor.Affine.Locality.Interface
public import StressTensor.Affine.Coupled
public import StressTensor.Affine.Padding

/-! Restriction of a one-cell difference with both Gaussian channels
kept. On the smaller domain the same observed sites are used, and
coordinates outside it are padded with zero model amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def RawShrink (ν : CriticalState) (A : Tensor) (s : ℕ) (α d N B : ℝ) : Prop :=
  ∀ (D E : Finset Site), E ⊆ D → ∀ (y : Site) (L l : ℝ), (s:ℝ) ≤ l → l ≤ L →
    Window D y L → Window E y l →
    ∀ (b : Site → ℝ) (T U : Finset ↥D),
      Dose ν s d b → (∀ i ∈ D, 0 ≤ b i) → (∀ i ∈ D, α ≤ varianceScale ν s * b i ^ 2) →
      (∀ i : ↥D, 3 * s < latticeRadius (i.val-y) → (i ∈ T ↔ i ∈ U)) →
      let v := velocity A y
      L2Bound (ν.val.toMeasure.prod (Ward.noise D))
        (fun z => (spinScore ν b v 0 U z - spinScore ν b v 0 T z) -
          (spinScore ν (padded E b) v 0 U z - spinScore ν (padded E b) v 0 T z))
        (B * (l / s)^(-N))

def RawEstimate (ν : CriticalState) (A : Tensor) (α d : ℝ) : Prop :=
  ∀ N : ℝ, 0 ≤ N → ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℕ in atTop, RawShrink ν A s α d N B

end StressTensor.Affine.Locality
end
