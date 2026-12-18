module

public import StressTensor.KernelScale.Basic
public import UniqueCFT.Lattice.Transfer.SensorAnnulus
public import UniqueCFT.Lattice.Transfer.Bounded

/-! Geometric inputs for convergence of three-dimensional spin records.
Only compact subsets of either open side enter the hypotheses. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer
open UniqueCFT.Coupling (localField law)
open StressTensor.KernelScale (space)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- The record eventually contains the samples of any compact local probe. -/
def Covers (a : ℕ → ℝ) (A : ℕ → Finset Site) (U : Set (Point 2)) : Prop :=
  ∀ B : Set (Point 2), IsCompact B → B ⊆ U →
    ∀ᶠ n in atTop, ∀ i, latticePoint (a n) i ∈ B → i ∈ A n

/-- A report in V separates the record from any compact remote probe. -/
def Screens (r : Realization ν p a μ) (A : ℕ → Finset Site) (W V : Set (Point 2)) : Prop :=
  ∀ (B : Set (Point 2)), IsCompact B → B ⊆ W → ∀ T : ℕ → Finset Site,
    (∀ n, ∀ i ∈ T n, latticePoint (a n) i ∈ B) →
    ∀ ε : ℝ, 0 < ε →
      Nonempty (Sensor (mΞ := localField V) ν r.spin (law μ) Prod.fst A T ε)

/-- The report can be chosen in an enlarged record with arbitrarily
small added projection of a given orthogonal vector. -/
def Localizes (r : Realization ν p a μ) (A : ℕ → Finset Site) (U W : Set (Point 2)) : Prop :=
  ∀ y : Lp ℝ 2 μ.toMeasure, (space μ U).starProjection y = 0 →
    ∀ δ : ℝ, 0 < δ → ∃ V : Set (Point 2), U ⊆ V ∧
      ‖(space μ V).starProjection y‖ < δ ∧ Screens r A W V

end StressTensor.KernelGerm
end
