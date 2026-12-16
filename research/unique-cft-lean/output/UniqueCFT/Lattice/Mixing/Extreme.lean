module

public import UniqueCFT.Analysis.OddsExtreme
public import UniqueCFT.Lattice.Mixing.Minor
public import UniqueCFT.Lattice.ExternalField.Wire

/-! Uniform odds bounds for spin blocks with arbitrary real background fields. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

variable {V : Type*} [Fintype V]

/-- The uniform pinning bound at zero field controls every minor at every field. -/
theorem crossRatioBound_of_wire (J : V → V → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (g : V → ℝ) (S T : Finset V) (hST : Disjoint S T) {d : ℝ} (hd : d < 1)
    (hw : ∀ t : ℝ, 0 < t → Wiring.wirePair J (pinField S t) (pinField T t) ≤ d) :
    CrossRatioBound (blockWeight J g S T) (((1 + d) / (1 - d)) ^ 2) := by
  apply (blockWeight_orderedMinor J hJ g S T).crossRatioBound
    (blockWeight_pos J g S T hST)
  rw [mul_comm, mul_comm (blockWeight J g S T ⊥ ⊤)]
  exact (blockWeight_extreme_le_zero J hJ g S T hST).trans
    (blockWeight_extreme_le_wire J S T hST hd hw)

end UniqueCFT.Mixing

end
