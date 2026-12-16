module

public import UniqueCFT.Model.Loop.RecordCover
public import UniqueCFT.Lattice.Curve.State

/-! The finite record choices associated to a quantum state of a
line cut. A cut already inside the quantum part is omitted from its
classical record. An idle side can be sampled either way. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Metric Narrow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def StateFull (M D : Set ℂ → VonNeumannAlgebra H) (g : Gate) (C : Bool → Set ℂ) : Prop :=
  ∀ s : State, s.Fits → ∀ v : CoverChoice,
    MixedExact M D (s.area g) (v.region C \ closure (s.area g))

inductive Record
  | none
  | first
  | guards
  | partialCut
  | both

namespace Record

def choice : Record → CoverChoice
  | .none => .none
  | .first => .first
  | _ => .both

def present (r : Record) (i : Bool) : Bool :=
  match r.choice with
  | .none => false
  | .first => !i
  | .both => true

def sampled (r : Record) (i : Bool) : Bool :=
  match r with
  | .partialCut => !i
  | .both => true
  | _ => false

def layer (r : Record) (g : Gate) :=
  match r with
  | .none => ∅
  | .first => g.guard false
  | .guards => g.guards
  | .partialCut => g.guards ∪ g.cut false
  | .both => g.marks

def accepts (r : Record) (s : State) : Prop :=
  ∀ i, r.present i = true →
    match s.part i with
    | .empty => True
    | .near | .rest => r.sampled i = true
    | .far => r.sampled i = true ∧ s.joint = false
    | .wing | .joined => r.sampled i = false

instance (r : Record) (s : State) : Decidable (r.accepts s) := by
  unfold accepts
  refine @Fintype.decidableForallFintype Bool _ ?_ _
  intro i
  dsimp only
  cases s.part i <;> infer_instance

variable {C : Bool → Set ℂ} {g : Gate} {i : Bool} {z : ℂ}

theorem mem_region (r : Record) :
    z ∈ r.choice.region C ↔ ∃ i, r.present i = true ∧ z ∈ C i := by
  cases r <;> simp [choice,CoverChoice.region,present,Bool.exists_bool]

theorem mem_layer (r : Record) :
    z ∈ r.layer g ↔ ∃ i, r.present i = true ∧
      (z ∈ g.guard i ∨ (r.sampled i = true ∧ z ∈ g.cut i)) := by
  cases r <;> simp [layer,choice,present,sampled,Gate.guards,Gate.marks,Gate.mark,
    Bool.exists_bool] <;> tauto

theorem piece_region (r : Record) (hg : g.Bounded) : Region (r.layer g) := by
  cases r
  · exact .empty
  · exact hg.guard false
  · exact hg.guards
  · exact hg.guards.union (hg.cut false)
  exact hg.marks

theorem choice_region (r : Record) (hc : g.Covering C) : Region (r.choice.region C) := by
  cases he : r.choice
  · exact .empty
  · exact hc.region false
  exact (hc.region false).union (hc.region true)

theorem within (r : Record) (hc : g.Covering C) : r.layer g ⊆ r.choice.region C := by
  intro z hz
  obtain ⟨i,hi,he⟩ := (r.mem_layer).mp hz
  exact (r.mem_region).mpr ⟨i,hi,hc.record i (he.elim Or.inr (fun h => Or.inl h.2))⟩

end Record

variable {P : Set ℂ} {g : Gate} {i : Bool} {z : ℂ} {s : State} {r : Record}

theorem Portion.inside (hg : g.Cuts P) (c : Portion) (i : Bool) :
    c.area g i ⊆ g.wing i := by
  cases c
  · exact empty_subset _
  · exact sdiff_subset.trans (hg.keep_inside i)
  · exact sdiff_subset
  · exact sdiff_subset
  · exact Subset.rfl
  exact union_subset sdiff_subset (hg.cut_wing i)

theorem State.lateral (hg : g.Cuts P) (i : Bool) :
    s.area g ⊆ (s.part i).area g i ∪ g.wing (!i) ∪ g.joint := by
  intro z hz
  rcases State.cases_area hz with hh|⟨j,hj⟩
  · exact Or.inr hh.2
  by_cases he : j=i
  · subst j; exact Or.inl (Or.inl hj)
  have hn : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  exact Or.inl (Or.inr (Portion.inside hg _ _ hj))

theorem Record.cut_clear (ha : r.accepts s) (hi : r.present i = true)
    (hc : r.sampled i = true) (hg : g.Cuts P) :
    Disjoint (s.area g) (g.cut i) := by
  have hl := ha i hi
  have ht : Disjoint ((s.part i).area g i) (g.cut i) := by
    cases he : s.part i <;> rw [he] at hl
    · exact empty_disjoint _
    · exact disjoint_left.mpr fun _ h k => h.2 (subset_closure k)
    · exact disjoint_left.mpr fun _ h k => h.2 (subset_closure (hg.cut_inside _ k))
    · exact disjoint_left.mpr fun _ h k => h.2 (subset_closure k)
    · simp [hc] at hl
    simp [hc] at hl
  exact (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨ht,(hg.across i).symm.mono_right (hg.cut_wing _)⟩,
    (hg.central i).symm.mono_right (hg.cut_wing _)⟩).mono_left (State.lateral hg i)

theorem Record.clear (ha : r.accepts s) (hg : g.Cuts P) :
    Disjoint (s.area g) (r.layer g) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  obtain ⟨i,hi,hh⟩ := r.mem_layer.mp hw
  rcases hh with he|he
  · rcases State.cases_area hz with hj|⟨j,hj⟩
    · exact disjoint_left.mp (hg.guard_joint i) he hj.2
    exact disjoint_left.mp (hg.guards_wing i j) he (Portion.inside hg _ _ hj)
  exact disjoint_left.mp (Record.cut_clear ha hi he.1 hg) hz he.2

end UniqueCFT.Entropy.Sweep.Curve.LineCut
