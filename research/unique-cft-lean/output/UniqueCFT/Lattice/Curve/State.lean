module

public import UniqueCFT.Lattice.Curve.GuardCover
public import Mathlib.Tactic.DeriveFintype

/-! The finite list of quantum regions used while moving the cut.
The rejoined version of a whole wing retains any omitted seams.
A state without the central disks can only hold distant pieces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set

inductive Portion
  | empty
  | near
  | far
  | rest
  | wing
  | joined
  deriving DecidableEq, Fintype

structure State where
  joint : Bool
  left : Portion
  right : Portion
  deriving DecidableEq, Fintype

def State.part (s : State) (i : Bool) : Portion := if i then s.right else s.left

def State.Fits (s : State) : Prop :=
  s.joint = true ∨ ∀ i, s.part i = .empty ∨ s.part i = .far

instance (s : State) : Decidable s.Fits := by unfold State.Fits; infer_instance

def Portion.area (c : Portion) (g : Gate) (i : Bool) : Set ℂ :=
  match c with
  | .empty => ∅
  | .near => g.keep i \ closure (g.cut i)
  | .far => g.wing i \ closure (g.keep i)
  | .rest => g.wing i \ closure (g.cut i)
  | .wing => g.wing i
  | .joined => (g.wing i \ closure (g.cut i)) ∪ g.cut i

def State.area (s : State) (g : Gate) : Set ℂ :=
  (if s.joint then g.joint else ∅) ∪ s.left.area g false ∪ s.right.area g true

theorem State.part_area (s : State) (g : Gate) (i : Bool) :
    (s.part i).area g i ⊆ s.area g := by
  cases i
  · exact subset_union_right.trans subset_union_left
  exact subset_union_right

theorem State.central {s : State} (g : Gate) (hj : s.joint = true) : g.joint ⊆ s.area g := by
  rw [State.area,hj,ite_eq_left rfl]
  exact subset_union_left.trans subset_union_left

theorem State.cases_area {s : State} {g : Gate} {z : ℂ} (hz : z ∈ s.area g) :
    (s.joint = true ∧ z ∈ g.joint) ∨ ∃ i, z ∈ (s.part i).area g i := by
  rcases hz with (hj|hl)|hr
  · split at hj
    · exact .inl ⟨by assumption,hj⟩
    exact hj.elim
  · exact .inr ⟨false,hl⟩
  exact .inr ⟨true,hr⟩

inductive CoverChoice
  | none
  | first
  | both
  deriving DecidableEq, Fintype

def CoverChoice.region (v : CoverChoice) (C : Bool → Set ℂ) : Set ℂ :=
  match v with
  | .none => ∅
  | .first => C false
  | .both => C false ∪ C true

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
