module

public import UniqueCFT.Lattice.Contact.Mean
public import UniqueCFT.Lattice.Contact.Positive
import UniqueCFT.Lattice.Mirror.Cover.Condition

/-! Unconditional contact comparison for critical cubic windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

universe u

/-- A local positive field has a response at any exterior point controlled
by the ordinary even-sublattice mass, uniformly over the ambient graph.
The same constants apply to pinning and to simultaneous pinning of two
intact layers, by `MeanBound.plus` and `MeanBound.plus_union`. -/
theorem exists_mean_bound (ν : CriticalState) :
    ∃ K D : ℕ, ∃ C : ℝ, 1 ≤ D ∧ 4 * D ≤ K ∧ 0 < C ∧ MeanBound.{u} ν K D C := by
  obtain ⟨A, hA, hsingle⟩ := Mirror.exists_single_boundary ν
  exact mean_bound_of_mirror (t₀ := 1) ν hA (fun t _ ht => hsingle t ht)

end UniqueCFT.Contact
end
