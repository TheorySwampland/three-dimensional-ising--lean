module

public import StressTensor.Affine.Locality.Raw

/-! Root mean square estimates for deterministic masks with an
arbitrary velocity and scalar amplitude variation. The boundary case
only reads the actual, untruncated experiment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Observation
open UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

structure Smooth (y : Site) (s : ℕ) (H : ℝ) (u : Site → Point 2) (γ : Site → ℝ) : Prop where
  value : ∀ j, |u y j| ≤ H * s
  lip : ∀ i i' j, |u i j - u i' j| ≤ 3 * H * latticeRadius (i-i')
  gain : ∀ i, |γ i| ≤ H

def RawCrop (ν : CriticalState) (s : ℕ) (α d H N B : ℝ) : Prop :=
  ∀ (D E : Finset Site), E ⊆ D → ∀ (y : Site) (L l : ℝ), (s:ℝ) ≤ l → l ≤ L →
    Window D y L → Window E y l →
    ∀ (b : Site → ℝ) (T U : Finset ↥D),
      Dose ν s d b → (∀ i ∈ D, 0 ≤ b i) → (∀ i ∈ D, α ≤ varianceScale ν s * b i ^ 2) →
      (∀ i : ↥D, 3 * s < latticeRadius (i.val-y) → (i ∈ T ↔ i ∈ U)) →
      ∀ (u : Site → Point 2) (γ : Site → ℝ), Smooth y s H u γ →
      L2Bound (ν.val.toMeasure.prod (Ward.noise D))
        (fun z => (spinScore ν b u γ U z - spinScore ν b u γ T z) -
          (spinScore ν (padded E b) u γ U z - spinScore ν (padded E b) u γ T z))
        (B * (l / s)^(-N))

def RawFar (ν : CriticalState) (s : ℕ) (α d H N B : ℝ) : Prop :=
  ∀ (D : Finset Site) (y : Site) (L : ℝ), (s:ℝ) ≤ L → Window D 0 L →
    L/2 ≤ (latticeRadius y : ℝ) → (latticeRadius y : ℝ) ≤ 16*L →
    ∀ (b : Site → ℝ) (T U : Finset ↥D),
      Dose ν s d b → (∀ i ∈ D, 0 ≤ b i) → (∀ i ∈ D, α ≤ varianceScale ν s * b i ^ 2) →
      (∀ i : ↥D, 3 * s < latticeRadius (i.val-y) → (i ∈ T ↔ i ∈ U)) →
      ∀ (u : Site → Point 2) (γ : Site → ℝ), Smooth y s H u γ →
      (∀ i, L/4 < (latticeRadius i : ℝ) → u i = 0 ∧ γ i = 0) →
      L2Bound (ν.val.toMeasure.prod (Ward.noise D))
        (fun z => spinScore ν b u γ U z - spinScore ν b u γ T z)
        (B * (L / s)^(-N))

def RawLocal (ν : CriticalState) (α d : ℝ) : Prop :=
  ∀ H N : ℝ, 0 < H → 0 ≤ N → ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℕ in atTop,
    RawCrop ν s α d H N B ∧ RawFar ν s α d H N B

end StressTensor.Affine.Locality
end
