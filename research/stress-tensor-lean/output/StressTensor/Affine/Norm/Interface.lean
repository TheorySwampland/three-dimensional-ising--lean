module

public import StressTensor.Affine.Norm.Basic
public import StressTensor.Affine.Translation.Shift
public import UniqueCFT.Lattice.Overlap.Input

/-! Root mean square bounds for a report whose model and physical
observation masks need not coincide. The constants are uniform in the
position, the mesh and the observed subset of the cube. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.Overlap UniqueCFT.Observation

variable (ν : CriticalState) (dmax : ℝ)

/-- A single localized velocity. The patch size is chosen before the
velocity bound, as required when a partition is adapted to the patch. -/
def LocalBound : Prop :=
  ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ H : ℝ, 0 < H → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ s : ℕ in atTop, ∀ (D : Finset Site) (b : Site → ℝ),
      (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
      ∀ (x : Site) (T : Finset ↥D) (u : Site → Point 2),
        (∀ i d, |u i d| ≤ H * s) →
        (∀ i j d, |u i d - u j d| ≤ H * latticeRadius (i - j)) →
        (∀ i, l * s / 2 ≤ latticeRadius (i - x) → u i = 0) →
        L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
          (score ν D b u 0) C

/-- A velocity on an arbitrary finite subset of a cube of radius Ms.
The norm bound is homogeneous in the local Lipschitz bound L. -/
def GlobalBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
    ∀ (o : Site) (D : Finset Site), (∀ i ∈ D, (latticeRadius (i-o) : ℝ) ≤ M*s) →
    ∀ b : Site → ℝ, (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
    ∀ (T : Finset ↥D) (L : ℝ), 0 ≤ L → ∀ v : Site → Point 2,
      (∀ i, (latticeRadius (i-o) : ℝ) ≤ (M+1)*s → ∀ d, |v i d| ≤ L*s) →
      (∀ i j, (latticeRadius (i-o) : ℝ) ≤ (M+1)*s → (latticeRadius (j-o) : ℝ) ≤ (M+1)*s →
        ∀ d, |v i d - v j d| ≤ L*latticeRadius (i-j)) →
      L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
        (score ν D b v 0) (C*M^3*L)

/-- Translation at unit speed in observation units. -/
def TranslationBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
    ∀ (o : Site) (D : Finset Site), (∀ i ∈ D, (latticeRadius (i-o) : ℝ) ≤ M*s) →
    ∀ b : Site → ℝ, (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
    ∀ (T : Finset ↥D) (d : Fin 3),
      L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
        (score ν D b (Translation.translation s d) 0) (C*M^3)

end StressTensor.Affine.Norm
end
