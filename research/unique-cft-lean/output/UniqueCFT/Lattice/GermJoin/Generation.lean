module

public import UniqueCFT.Lattice.GermJoin.Unbounded
public import UniqueCFT.Lattice.GermJoin.Event

/-! Neither a coupling nor a choice of refining subsequence appears
in the conclusion. All reading identities are statements about μ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Metric Set
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

/-- A positive-distance joining result suffices for local generation
in every region with rectifiable boundary. -/
theorem locallyGenerated_of_separated (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hj : SeparatedJoin μ) : LocallyGenerated μ := by
  obtain ⟨_, _, ⟨r⟩⟩ := Transfer.exists_realization (ν := ν) hμ
  intro m U Γ hb hΓ hloc
  exact r.germ_generated hj m hb hΓ hloc

end UniqueCFT.Coupling
end
