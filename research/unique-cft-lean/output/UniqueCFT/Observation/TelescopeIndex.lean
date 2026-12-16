module

public import UniqueCFT.Observation.LayerData
public import Mathlib.Data.Fintype.BigOperators

/-! Enumerate the contribution of every cell in an observation table once.
The order of revelation may mix the core, the outer layers and both
reflection classes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

/-- An index retains the reflection class of a cell. -/
abbrev Layer.Index (A : Layer) := Fin A.ordinary.size ⊕ Fin A.exceptional.size

def Layer.cell (A : Layer) : A.Index → Cell :=
  Sum.elim A.ordinary.cell A.exceptional.cell

theorem Layer.sum_raw (A : Layer) : ∑ z, (A.cell z).raw = A.total := by
  rw [Fintype.sum_sum_type]
  rfl

/-- A global cell label specifies either a core cell or its outer layer
together with a label inside that layer. -/
abbrev Table.Index (T : Table) := T.core.Index ⊕ (Σ i : Fin T.k, (T.outer i).Index)

def Table.cell (T : Table) : T.Index → Cell :=
  Sum.elim T.core.cell fun z => (T.outer z.1).cell z.2

theorem Table.sum_raw (T : Table) :
    ∑ z, (T.cell z).raw = T.core.total + ∑ i, (T.outer i).total := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  exact congrArg₂ (· + ·) T.core.sum_raw (Finset.sum_congr rfl fun i _ => (T.outer i).sum_raw)

end UniqueCFT.Observation
end
