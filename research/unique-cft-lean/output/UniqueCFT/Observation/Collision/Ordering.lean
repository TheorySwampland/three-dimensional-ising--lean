module

public import UniqueCFT.Observation.Collision.Derivative
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Label order for a branch of the cover

The order of removed variables is fixed by the first one, two, or three
slots. The nearby witnesses are retained among the other variables and
are singled out by a finite set of their new indices.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open scoped Classical

variable {N n m : ℕ}

namespace Branch

/-- Labels whose positions are fixed before the conditioning step. -/
def fixed (l : Fin 4 → Fin n) : (b : Branch N) → Fin b.removed → Fin n
  | .single | .crowdedSingle _ => ![l 0]
  | .cancellation _ | .pair _ | .crowdedPair _ _ => ![l 0, l 1]
  | .triple _ _ | .crowdedTriple _ _ _ => ![l 0, l 1, l 2]

/-- Labels kept in the smaller integration windows. -/
def witness (l : Fin 4 → Fin n) : Branch N → Finset (Fin n)
  | .crowdedPair _ _ => {l 2, l 3}
  | .crowdedSingle _ => {l 1, l 2, l 3}
  | .crowdedTriple _ _ _ => {l 3}
  | _ => ∅

/-- A legal choice of labels has no repetitions in the slots it uses. -/
structure Distinct (b : Branch N) (l : Fin 4 → Fin n) : Prop where
  inj : Function.Injective (b.fixed l)
  disjoint : ∀ i, b.fixed l i ∉ b.witness l
  card : (b.witness l).card = b.nearby

/-- An ordering of all labels adapted to this branch. -/
structure Ordering (b : Branch N) (l : Fin 4 → Fin n) (m : ℕ) where
  e : Fin b.removed ⊕ Fin m ≃ Fin n
  left : ∀ i, e (.inl i) = b.fixed l i

variable {b : Branch N} {l : Fin 4 → Fin n}

theorem Distinct.exists_ordering (h : b.Distinct l) : ∃ m, Nonempty (b.Ordering l m) := by
  let s := Set.range (b.fixed l)
  let e := (Equiv.sumCongr (Equiv.ofInjective (b.fixed l) h.inj)
    (Fintype.equivFin ↥sᶜ).symm).trans (Equiv.Set.sumCompl s)
  exact ⟨Fintype.card ↥sᶜ, ⟨e, fun _ => rfl⟩⟩

namespace Ordering

variable (o : b.Ordering l m)

/-- Indices of the remaining labels with reduced window width. -/
def near : Finset (Fin m) := Finset.univ.filter fun i => o.e (.inr i) ∈ b.witness l

@[simp] theorem mem_near (i : Fin m) : i ∈ o.near ↔ o.e (.inr i) ∈ b.witness l := by
  simp [near]

theorem right_ne_fixed (i : Fin m) (j : Fin b.removed) : o.e (.inr i) ≠ b.fixed l j := by
  rw [← o.left]
  exact o.e.injective.ne (by simp)

theorem card_near (h : b.Distinct l) : o.near.card = b.nearby := by
  rw [← h.card]
  refine Finset.card_bij (fun i _ => o.e (.inr i)) (fun i hi => (o.mem_near i).mp hi)
    (fun i _ j _ he => Sum.inr.inj (o.e.injective he)) ?_
  intro j hj
  obtain ⟨i | i, rfl⟩ := o.e.surjective j
  · rw [o.left] at hj
    exact (h.disjoint i hj).elim
  · exact ⟨i, (o.mem_near i).mpr hj, rfl⟩

theorem fixed_assemble {X : Type*} [MeasurableSpace X] (y : Fin b.removed → X)
    (x : Fin m → X) : (assemble o.e y x) ∘ b.fixed l = y := by
  funext i
  simp [← o.left]

end Ordering
end Branch

namespace Geometry

variable {X : Type*} [PseudoMetricSpace X] {x : Fin n → X} {g : Geometry}

private theorem distinct_single (a : Fin n) : Function.Injective ![a] :=
  fun _ _ _ => Subsingleton.elim _ _

private theorem distinct_pair {a b : Fin n} (h : b ≠ a) :
    Function.Injective ![a, b] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm]

private theorem distinct_triple {a b c : Fin n} (h : b ≠ a) (h' : c ≠ a) (h'' : c ≠ b) :
    Function.Injective ![a, b, c] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm, h', h'.symm, h'', h''.symm]

private theorem avoid_one {a : Fin n} {S : Finset (Fin n)} (h : a ∉ S) :
    ∀ i, ![a] i ∉ S := by intro i; fin_cases i; exact h

private theorem avoid_two {a b : Fin n} {S : Finset (Fin n)} (h : a ∉ S) (h' : b ∉ S) :
    ∀ i, ![a, b] i ∉ S := by intro i; fin_cases i <;> assumption

private theorem avoid_three {a b c : Fin n} {S : Finset (Fin n)}
    (h : a ∉ S) (h' : b ∉ S) (h'' : c ∉ S) :
    ∀ i, ![a, b, c] i ∉ S := by intro i; fin_cases i <;> assumption

private theorem card_pair {a b : Fin n} (h : a ≠ b) : ({a, b} : Finset (Fin n)).card = 2 := by
  simp [h]

private theorem card_triple {a b c : Fin n} (h : a ≠ b) (h' : a ≠ c) (h'' : b ≠ c) :
    ({a, b, c} : Finset (Fin n)).card = 3 := by
  simp [h, h', h'']

/-- Every possible choice of witnesses can be put in the required order.
This uses no selection among ties. -/
theorem distinct_of_legal {l : Fin 4 → Fin n} {b : Branch N}
    (h : g.legal x (l 0) (l 1) (l 2) (l 3) b) : b.Distinct l := by
  cases b <;>
    simp only [legal, isolated, cluster, crowded, Nearest, Third, Fourth] at h
  all_goals
    constructor
    · first
      | apply distinct_single
      | (apply distinct_pair; grind)
      | apply distinct_triple <;> grind
    · first
      | apply avoid_one
      | apply avoid_two
      | apply avoid_three
      all_goals simp only [Branch.witness, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
      all_goals grind
    · simp only [Branch.witness, Branch.nearby]
      first
      | rfl
      | (apply card_pair; grind)
      | apply card_triple <;> grind

end Geometry
end UniqueCFT.Observation.Collision
end
