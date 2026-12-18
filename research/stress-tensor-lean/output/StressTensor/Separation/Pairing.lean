module

public import StressTensor.Separation.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! The same-orbit hypothesis and its ordered finite-dimensional expansion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open QFTInfra.Foundation

/-- Vanishing matrix elements for arbitrary products of B in a region X. -/
def pairs (E : MatrixElement) (X : Set (Point 2)) : Prop :=
  ∀ l : List (Fin 4 × Point 2),
    (∀ b ∈ l, b.1 ≠ 0 ∧ b.2 ∈ X) →
    l.Pairwise (fun p q => Apart p.2 q.2) →
    matrix E (l.map fun p => (p.1, p.2, p.2)) = 0

def centers (p : Pairing) : List (Point 2) := p.flatMap fun t => [t.2.1, t.2.2]

/-- A word whose orbits are disjoint and contained in the open chamber
before taking the four images. -/
def Good (p : Pairing) : Prop :=
  (∀ x ∈ centers p, Chamber x) ∧ (centers p).Pairwise Apart

/-- Separate the arguments of every C, now allowing the identity pairing. -/
def separated (E : MatrixElement) : Prop :=
  ∀ p, Good p → matrix E p = 0

variable {k : ℕ}

/-- The ordered point list for arbitrary pairs of orbit elements. -/
def configuration (x : Config 2 k) (a g : Fin k → Fin 4) : Config 2 (k * 2) :=
  fun j =>
    let p := finProdFinEquiv.symm j
    act (if p.2 = 0 then g p.1 else op (g p.1) (a p.1)) (x p.1)

theorem configuration_apply (x : Config 2 k) (a g : Fin k → Fin 4) (i : Fin k) (b : Fin 2) :
    configuration x a g (finProdFinEquiv (i, b)) =
      act (if b = 0 then g i else op (g i) (a i)) (x i) := by
  simp only [configuration, Equiv.symm_apply_apply]

theorem configuration_list (x : Config 2 k) (a g : Fin k → Fin 4) :
    List.ofFn (configuration x a g) =
      (List.ofFn (fun i => [act (g i) (x i), act (op (g i) (a i)) (x i)])).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have he (b : Fin 2) {h : (i : ℕ) * 2 + b.val < k * 2} :
      (⟨i.val * 2 + b.val, h⟩ : Fin (k * 2)) = finProdFinEquiv (i, b) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [he, configuration_apply, List.ofFn_succ, List.ofFn_zero]
  simp

/-- Each orbit supplies an independent label g. The ordering uses the
usual product equivalence Fin k × Fin 2 ≃ Fin (k*2). -/
theorem matrix_ofFn (E : MatrixElement) (x : Config 2 k) (a : Fin k → Fin 4) :
    matrix E (List.ofFn (fun i => (a i, x i, x i))) =
      ∑ g : Fin k → Fin 4, E (List.ofFn (configuration x a g)) := by
  induction k generalizing E with
  | zero =>
    simp
  | succ k ih =>
    let F := fun g : Fin (k + 1) → Fin 4 => E (List.ofFn (configuration x a g))
    rw [List.ofFn_succ, matrix_cons, ih (C E (a 0) (x 0) (x 0)) (fun i => x i.succ) (fun i => a i.succ)]
    change _ = ∑ g, F g
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 4)).sum_comp F,
      Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro g _
    simp only [C]
    apply Finset.sum_congr rfl
    intro b _
    simp only [F, Fin.consEquiv_apply, configuration_list]
    congr 1
    rw [List.ofFn_succ]
    simp

end StressTensor.Separation
end
