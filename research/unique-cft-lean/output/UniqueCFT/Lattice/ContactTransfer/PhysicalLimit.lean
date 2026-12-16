module

public import UniqueCFT.Lattice.ContactTransfer.Actual
public import UniqueCFT.Lattice.Strip.Window.Actual

/-! The three trial conditions for contact on the full reciprocal mesh.
The inner and outer observations are those of the same scaling limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep StripWindow Planar Filter Set
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)

include hμ hN ha

theorem physical_trials :
    WindowTrials (vacuum globalGerm μ.toMeasure) D.net N :=
  trials_of_limit (ν := ν) hμ D hN ha (localization_of_limit (ν := ν) D hμ)

theorem physical_countable :
    {r : ℝ | 0 < r ∧ ¬ ∀ s : ℕ → ℝ, Tendsto s atTop (nhds r) →
      NetTrials (vacuum globalGerm μ.toMeasure) D.net r N s}.Countable :=
  actual_countable (ν := ν) hμ D hN ha (localization_of_limit (ν := ν) D hμ)

end UniqueCFT.ContactTransfer
end
