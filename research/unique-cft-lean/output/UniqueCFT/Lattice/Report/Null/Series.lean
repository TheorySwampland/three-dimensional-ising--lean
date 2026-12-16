module

public import UniqueCFT.Lattice.Report.Null.Rapid
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-! Partial sums of the changes in the exterior resampling operators.
At every finite cutoff all earlier changes are killed by the new
exterior expectation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Rapid

variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

def kernel (F : Rapid R E) (P : ℕ → Module.End R E) : Submodule R E where
  carrier := {x | (fun n => P n x) ∈ F.sequences}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,map_zero]
    exact F.sequences.zero_mem
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq,map_add]
    exact F.sequences.add_mem hx hy
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_ofPred_eq,map_smul]
    exact F.sequences.smul_mem a hx

def Preserves (F : Rapid R E) (P : ℕ → Module.End R E) : Prop :=
  ∀ u ∈ F.sequences, (fun n => P n (u n)) ∈ F.sequences

def Nested (P : ℕ → Module.End R E) : Prop :=
  ∀ i j : ℕ, i ≤ j → ∀ x, P j (P i x) = P j x

def previous (P : ℕ → Module.End R E) : ℕ → Module.End R E :=
  delay _ LinearMap.id P

def changeAt (P Q : ℕ → Module.End R E) (n : ℕ) : Module.End R E :=
  (LinearMap.id - Q n).comp (previous P n)

def partialSum (P Q : ℕ → Module.End R E) (m : ℕ) : Module.End R E :=
  ∑ j ∈ Finset.range m, changeAt P Q j

variable {P Q : ℕ → Module.End R E} {F : Rapid R E} {x : E}

theorem previous_zero (P : ℕ → Module.End R E) : previous P 0 = LinearMap.id := rfl

theorem previous_succ (P : ℕ → Module.End R E) (n : ℕ) : previous P (n+1) = P n := rfl

theorem previous_mem (h : x ∈ F.kernel P) :
    (fun n => previous P n x) ∈ F.sequences := by
  have he : (fun n => previous P n x) = delay _ x (fun n => P n x) := by
    funext n
    cases n <;> rfl
  rw [he]
  exact F.delayed x _ h

theorem Nested.collapse (h : Nested P) (n : ℕ) (x : E) :
    P n (previous P n x) = P n x := by
  cases n with
  | zero => rfl
  | succ n => exact h n _ (Nat.le_succ _) x

theorem partialSum_succ (P Q : ℕ → Module.End R E) (n : ℕ) (x : E) :
    partialSum P Q (n+1) x = partialSum P Q n x + (previous P n x - Q n (previous P n x)) := by
  rw [partialSum,Finset.sum_range_succ,LinearMap.add_apply]
  rfl

theorem changes_fast (h : x ∈ F.kernel P) (hQ : F.Preserves Q) :
    (fun n => partialSum P Q (n+1) x - partialSum P Q n x) ∈ F.sequences := by
  simp only [partialSum_succ,add_sub_cancel_left]
  exact F.sequences.sub_mem (previous_mem h) (hQ _ (previous_mem h))

theorem Nested.kill (h : Nested Q) (P : ℕ → Module.End R E) (n : ℕ) (x : E) :
    Q n (partialSum P Q n x) = 0 := by
  rw [partialSum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [changeAt,LinearMap.comp_apply,LinearMap.sub_apply,map_sub,
    h j n (Finset.mem_range.mp hj).le,LinearMap.id_apply,sub_self]

theorem limit_mem (h : Nested Q) (hQ : F.Preserves Q) {z : E}
    (hz : F.Tends (fun n => partialSum P Q n x) z) : z ∈ F.kernel Q := by
  have hh := hQ (fun n => partialSum P Q n x-z) hz
  simp only [map_sub,h.kill,zero_sub] at hh
  have he := F.sequences.neg_mem hh
  change (fun n => -( -(Q n z))) ∈ F.sequences at he
  simp only [neg_neg] at he
  exact he

end UniqueCFT.Report.Null.Rapid
end
