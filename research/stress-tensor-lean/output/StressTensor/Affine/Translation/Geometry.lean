module

public import StressTensor.Affine.Amplified.Mask
public import StressTensor.Affine.Edge.Partition
public import StressTensor.Affine.Norm.Interface
public import UniqueCFT.Lattice.Report.Response.PredictionBound

/-! Quantitative assumptions on the two masks of one finite observation.
The projection may be chosen separately for each center and direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def exponent : ℝ := 1/10000

/-- A sufficient geometric condition for the power estimate. The volume
parameter M may include a fixed multiplicative allowance for boundary cells. -/
def Geometry (ν : CriticalState) (d : ℝ) (L : ℕ) (s : ℕ) (M : ℝ)
    (D : Finset Site) (o : Site) (b : Site → ℝ) (S : Finset ↥D) (e : Fin 3) : Prop :=
  (∀ i ∈ D, (latticeRadius (i-o) : ℝ) ≤ M*s) ∧
  (D.card : ℝ) ≤ M^3 * (s:ℝ)^3 ∧
  (∀ i, (b i)^2 ≤ d / UniqueCFT.Overlap.varianceScale ν s) ∧
  ∃ (κ : Type) (_ft : Fintype κ) (_de : DecidableEq κ) (π : ↥D → κ)
    (bad bad' : Finset ↥D),
    (Fintype.card κ:ℝ) ≤ 8 * (s:ℝ)^(6*exponent) ∧
    Edge.Partition ν π b s ((s:ℝ)^(-exponent)/2) L d e ∧
    (∀ i j, π i = π j → (latticeRadius (i.val - j.val) : ℝ) ≤ 2*(s:ℝ)^(-exponent)*s) ∧
    (bad.card : ℝ) ≤ (s:ℝ)^(-exponent)*M^3*(s:ℝ)^3 ∧
    (∀ i j, π i = π j → i ∉ bad → b i.val = b j.val) ∧
    (bad'.card : ℝ) ≤ (s:ℝ)^(-exponent)*M^3*(s:ℝ)^3 ∧
    (∀ i j, π i = π j → i ∉ bad' → Amplified.mask S b i.val = Amplified.mask S b j.val)

open Filter
open UniqueCFT.Report.Response (size)

/-- The noise average is small in the first absolute moment of the
original spins, uniformly over the stated model and observation masks. -/
def Power (ν : CriticalState) (d : ℝ) (L : ℕ) : Prop :=
  ∃ η κ C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < C ∧
    ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ (s:ℝ)^η →
      ∀ (D : Finset Site) (o : Site) (b : Site → ℝ) (S : Finset ↥D) (e : Fin 3),
        Geometry ν d L s M D o b S e →
          size ν (meanScore ν D b (translation s e) 0 S) ≤ C * (s:ℝ)^(-κ)

end StressTensor.Affine.Translation
end
