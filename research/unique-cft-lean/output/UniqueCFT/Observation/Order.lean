module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals

/-! Revelation of an arbitrary finite family of cells. Every strict order
of revelation gives the same total, including on the empty family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Finset

/-- Rank of each cell in a total order, starting at rank zero. -/
abbrev Priority (ι : Type*) [Fintype ι] := ι ≃ Fin (Fintype.card ι)

variable {ι A : Type*} [Fintype ι]

/-- The cells revealed after the first k steps. -/
def Priority.revealed (π : Priority ι) (k : ℕ) : Finset ι :=
  univ.filter fun z => (π z).val < k

/-- The cell z is still masked at this stage. -/
def Priority.predecessors (π : Priority ι) (z : ι) : Finset ι :=
  π.revealed (π z).val

@[simp] theorem Priority.mem_revealed (π : Priority ι) (k : ℕ) (z : ι) :
    z ∈ π.revealed k ↔ (π z).val < k := by
  simp [revealed]

@[simp] theorem Priority.mem_predecessors (π : Priority ι) (z w : ι) :
    w ∈ π.predecessors z ↔ π w < π z := by
  simp only [predecessors, mem_revealed, Fin.lt_def]

@[simp] theorem Priority.notMem_predecessors (π : Priority ι) (z : ι) :
    z ∉ π.predecessors z := by simp

@[simp] theorem Priority.revealed_zero (π : Priority ι) : π.revealed 0 = ∅ := by
  ext
  simp

@[simp] theorem Priority.revealed_card (π : Priority ι) :
    π.revealed (Fintype.card ι) = univ := by
  ext z
  simp

variable [DecidableEq ι]

theorem Priority.revealed_succ (π : Priority ι) (z : ι) :
    π.revealed ((π z).val + 1) = insert z (π.predecessors z) := by
  ext w
  rw [mem_revealed, mem_insert, mem_predecessors, Fin.lt_def, Nat.lt_succ_iff,
    le_iff_eq_or_lt, ← Fin.ext_iff, π.injective.eq_iff]

variable [AddCommGroup A]

/-- Difference of an observable as one more cell becomes visible. -/
def cellIncrement (L : Finset ι → A) (z : ι) (S : Finset ι) : A :=
  L (insert z S) - L S

/-- The telescoping identity is pathwise and requires no probability law. -/
theorem Priority.telescope (π : Priority ι) (L : Finset ι → A) :
    ∑ z, cellIncrement L z (π.predecessors z) = L univ - L ∅ := by
  let f := fun k => L (π.revealed k)
  calc
    _ = ∑ z, (f ((π z).val + 1) - f (π z).val) := by
      simp only [f, Priority.revealed_succ, cellIncrement, Priority.predecessors]
    _ = ∑ i : Fin (Fintype.card ι), (f (i.val + 1) - f i.val) :=
      π.sum_comp fun i => f (i.val + 1) - f i.val
    _ = ∑ i ∈ range (Fintype.card ι), (f (i + 1) - f i) :=
      Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) _
    _ = _ := by rw [sum_range_sub]; simp [f]

end UniqueCFT.Observation
end
