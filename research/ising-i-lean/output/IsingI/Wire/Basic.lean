module

public import NonGaussianQFT.Fold.Basic

/-! Finite sets of parity sources on a wire. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V : Type} [DecidableEq V]

/-- Boundary source placing one label on each vertex of the set. -/
def src (S : Finset V) : Source V := ∑ x ∈ S, Current.vertex x

/-- Subsets with prescribed parity of cardinality. -/
def subs (W : Finset V) (b : ZMod 2) : Finset (Finset V) :=
  W.powerset.filter fun S => (S.card : ZMod 2) = b

omit [DecidableEq V] in
@[simp] theorem mem_subs {W S : Finset V} {b : ZMod 2} :
    S ∈ subs W b ↔ S ⊆ W ∧ (S.card : ZMod 2) = b := by simp [subs]

@[simp] theorem src_empty : src (∅ : Finset V) = 0 := by simp [src]

theorem src_supported {S W : Finset V} (h : S ⊆ W) : SupportedIn (src S) W := by
  intro x hx
  simp only [src, Finset.sum_apply, Current.vertex, Pi.single_apply, Finset.sum_ite_eq]
  exact ite_eq_right (fun hs => hx (h hs))

private def toggle (y : V) (S : Finset V) := if y ∈ S then S.erase y else insert y S

private theorem toggle_toggle (y : V) (S : Finset V) : toggle y (toggle y S) = S := by
  by_cases h : y ∈ S
  · simp [toggle, h]
  · simp [toggle, h]

private theorem toggle_src (y : V) (S : Finset V) :
    src (toggle y S) = src S + Current.vertex y := by
  have hcancel : Current.vertex y + Current.vertex y = 0 := by
    funext x
    exact CharTwo.add_self_eq_zero _
  by_cases h : y ∈ S
  · have he : src S = Current.vertex y + src (S.erase y) :=
      (Finset.add_sum_erase _ _ h).symm
    rw [toggle, ite_eq_left h, he, add_comm (Current.vertex y), add_assoc, hcancel, add_zero]
  · rw [toggle, ite_eq_right h, src, Finset.sum_insert h, add_comm]
    rfl

private theorem toggle_subs {y : V} {W S : Finset V} (hy : y ∈ W) {b : ZMod 2}
    (hS : S ∈ subs W b) : toggle y S ∈ subs W (b + 1) := by
  obtain ⟨hs, rfl⟩ := mem_subs.mp hS
  rw [mem_subs]
  by_cases h : y ∈ S
  · rw [toggle, ite_eq_left h]
    refine ⟨(Finset.erase_subset _ _).trans hs, ?_⟩
    have hc : ((S.erase y).card : ZMod 2) + 1 = (S.card : ZMod 2) := by
      rw [← Nat.cast_one (R := ZMod 2), ← Nat.cast_add, Finset.card_erase_add_one h]
    rw [← hc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [toggle, ite_eq_right h, Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
    exact ⟨Finset.insert_subset hy hs, rfl⟩

/-- Toggling a fixed label bijects the two parity classes. -/
theorem sum_toggle {y : V} {W : Finset V} (hy : y ∈ W) (F : Source V → ℝ) :
    (∑ S ∈ subs W 0, F (src S + Current.vertex y)) = ∑ S ∈ subs W 1, F (src S) := by
  refine Finset.sum_bij (fun S _ => toggle y S) ?_ ?_ ?_ ?_
  · exact fun _ h => by simpa using toggle_subs hy h
  · exact fun S _ T _ he => by simpa only [toggle_toggle] using congrArg (toggle y) he
  · exact fun S h => ⟨_, by simpa only [CharTwo.add_self_eq_zero] using toggle_subs hy h,
      toggle_toggle y S⟩
  · exact fun S _ => congrArg F (toggle_src y S).symm

end IsingI.Wire
end
