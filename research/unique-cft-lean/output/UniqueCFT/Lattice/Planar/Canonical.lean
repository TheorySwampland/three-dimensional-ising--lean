module

public import UniqueCFT.Lattice.Planar.Physical
public import UniqueCFT.Lattice.PlaneReferencePatch

/-! The time-zero net of a subsequential field law, constructed
without choosing window data in the statement. Any realization of
that same law recovers the identical net of operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Coupling Sweep MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

def canonical (hμ : IsSubsequentialScalingLimit ν p a μ) : Records μ :=
  (Records.nonempty_of_limit (ν := ν) hμ).some

variable (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem canonical_eq (D : Records μ) : (canonical (ν := ν) hμ).net = D.net :=
  (canonical (ν := ν) hμ).unique_of_limit (ν := ν) hμ D

theorem canonical_eq_realization {ρ : CriticalState} {q : NormalizationTest} {b : ℕ → ℝ}
    (r : UniqueCFT.Transfer.Realization ρ q b μ) :
    (canonical (ν := ν) hμ).net = (Records.ofRealization r).net :=
  canonical_eq (ν := ν) hμ _

theorem physical_net :
    ∃ M : Set ℂ → VonNeumannAlgebra (Space globalGerm μ.toMeasure),
      (∀ D : Records μ, M = D.net) ∧ PlanarLocal M ∧
      PlanarRigid (vacuum globalGerm μ.toMeasure) M ∧ ∀ r : ℝ, CircleCover M r := by
  let D := canonical (ν := ν) hμ
  exact ⟨D.net, canonical_eq (ν := ν) hμ, D.local_of_limit (ν := ν) hμ,
    D.rigid_of_limit (ν := ν) hμ, D.circleCover_of_limit (ν := ν) hμ⟩

end UniqueCFT.Entropy.Planar
end
