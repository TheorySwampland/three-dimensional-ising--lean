module

public import UniqueCFT.Model.Loop.Admit
public import UniqueCFT.Lattice.Curve.Window
public import UniqueCFT.Lattice.Curve.Openness

/-! Every bounded part of an open gate yields a window with a
rectifiable boundary. No boundedness of the hole is needed. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Bornology

structure Bounded (g : Gate) : Prop where
  regions : g.Regions
  opened : g.OpenSets
  bound : ∀ i, IsBounded (g.wing i)

namespace Bounded

private theorem finite_region {F : ℕ → Set ℂ} {n : ℕ}
    (h : ∀ k < n, Region (F k)) : Region (collect F n) := by
  induction n with
  | zero => simpa [collect] using Region.empty
  | succ n ih =>
    have he : collect F (n+1) = F n ∪ collect F n := by
      ext z
      simp only [collect,mem_iUnion,mem_union]
      constructor
      · rintro ⟨k,hk,hz⟩
        rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|ha
        · exact Or.inl hz
        exact Or.inr ⟨k,ha,hz⟩
      rintro (hz|⟨k,hk,hz⟩)
      · exact ⟨n,Nat.lt_succ_self _,hz⟩
      exact ⟨k,Nat.lt_succ_of_lt hk,hz⟩
    rw [he]
    exact (h n (Nat.lt_succ_self n)).union (ih fun k hk => h k (Nat.lt_succ_of_lt hk))

variable {g : Gate} (h : g.Bounded)

include h

theorem base (k : ℕ) (hk : k < g.count) : Region (g.base k) :=
  ⟨h.opened.base k hk,(h.regions.base k hk).2,(h.regions.base k hk).1⟩

theorem piece (i : Bool) (k : ℕ) (hk : k < g.count) : Region (g.piece i k) :=
  ⟨h.opened.piece i k hk,(h.regions.piece i k hk).2,(h.regions.piece i k hk).1⟩

theorem joint : Region g.joint := finite_region h.base

theorem ends (i : Bool) : Region (g.ends i) := finite_region (h.piece i)

theorem wing (i : Bool) : Region (g.wing i) :=
  ⟨h.opened.wing i,h.bound i,h.regions.wing i⟩

theorem keep (i : Bool) : Region (g.keep i) :=
  ⟨h.opened.keep i,(h.regions.keep i).2,(h.regions.keep i).1⟩

theorem guard (i : Bool) : Region (g.guard i) :=
  ⟨h.opened.guard i,(h.regions.guard i).2,(h.regions.guard i).1⟩

theorem cut (i : Bool) : Region (g.cut i) :=
  ⟨h.opened.cut i,(h.regions.cut i).2,(h.regions.cut i).1⟩

theorem near (i : Bool) : Region (g.near i) := (h.keep i).remove (h.cut i)

theorem far (i : Bool) : Region (g.far i) := (h.wing i).remove (h.keep i)

theorem rest (i : Bool) : Region (g.rest i) := (h.wing i).remove (h.cut i)

theorem restore (i : Bool) : Region (g.restore i) := (h.keep i).union (h.guard i)

theorem mark (i : Bool) : Region (g.mark i) := (h.cut i).union (h.guard i)

theorem marks : Region g.marks := (h.mark false).union (h.mark true)

theorem guards : Region g.guards := (h.guard false).union (h.guard true)

theorem priorCut (i : Bool) : Region (g.priorCut i) := by
  cases i
  · exact h.guards
  exact h.guards.union (h.cut false)

theorem priorGuard (i : Bool) : Region (g.priorGuard i) := by
  cases i
  · exact Region.empty
  exact h.guard false

theorem farOther (i : Bool) : Region (g.farOther i) := by
  cases i
  · exact h.near true
  exact h.rest false

theorem cutOther (i : Bool) : Region (g.cutOther i) := by
  cases i
  · exact h.wing true
  exact h.rest false

end Bounded
end UniqueCFT.Entropy.Sweep.Curve.Gate
end
