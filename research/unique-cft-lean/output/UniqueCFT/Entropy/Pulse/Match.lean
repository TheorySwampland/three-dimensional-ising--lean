module

public import UniqueCFT.Entropy.Pulse.Expense
public import UniqueCFT.Entropy.Pulse.Transport

/-!
# Synchronized local changes in two placements

A matched change has a common finite rectangular charge and a single
motion identifying the two segments and the remainder. Finiteness of
both exterior readings then propagates along paths traversed in
either direction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ}

/-- An elementary directed change. The stationary rail need not be flat. -/
structure Alteration (a : Placement r) (i j : ι) where
  side : Bool
  grow : i ≤ j
  same : r.moving (!side) i = r.moving (!side) j
  part : Opening (a.wedge side grow same)

namespace Alteration

variable {a : Placement r} {i j : ι} (x : Alteration a i j)

theorem finite_total (v : Vacuum Ω) (hf : x.part.rectangle ≠ ⊤) :
    (a.wedge x.side x.grow x.same).total ≠ ⊤ :=
  (ENNReal.add_ne_top.mp ((x.part.split v.chain) ▸ hf)).1

theorem finite_iff (v : Vacuum Ω) (hf : x.part.rectangle ≠ ⊤) :
    a.loss i ≠ ⊤ ↔ a.loss j ≠ ⊤ := by
  apply a.finite_iff v x.grow
  rw [a.expense_move v x.side x.grow x.same]
  exact x.finite_total v hf

end Alteration

variable {a : Placement r} {b : Placement s} {i j : ι × κ}

def Matched (a : Placement r) (b : Placement s) (i j : ι × κ) : Prop :=
  ∃ (x : Alteration a i.1 j.1) (y : Alteration b i.2 j.2),
    x.part.rectangle ≠ ⊤ ∧ x.part.rectangle = y.part.rectangle ∧
    Nonempty (x.part.Transport y.part)

def measured (a : Placement r) (b : Placement s) (z i : ι × κ) : Reading × Reading :=
  (a.reading z.1 i.1, b.reading z.2 i.2)

def finiteLoss (a : Placement r) (b : Placement s) (i : ι × κ) :=
  a.loss i.1 ≠ ⊤ ∧ b.loss i.2 ≠ ⊤

namespace Matched

theorem of_motion (v : Vacuum Ω) (x : Alteration a i.1 j.1) (y : Alteration b i.2 j.2)
    (hf : x.part.rectangle ≠ ⊤) (he : x.part.rectangle = y.part.rectangle)
    (u : Geometry.Wedge.Motion H) (hu : u Ω = Ω)
    (h₀ : Geometry.Wedge.conjugate u (a.segment i.1) = b.segment i.2)
    (h₁ : Geometry.Wedge.conjugate u (a.segment j.1) = b.segment j.2)
    (hd : Geometry.Wedge.conjugate u x.part.rest = y.part.rest) : Matched a b i j :=
  ⟨x, y, hf, he, ⟨Opening.Transport.of_motion u v.unit hu h₀ h₁ hd⟩⟩

theorem finite (h : Matched a b i j) (v : Vacuum Ω) :
    finiteLoss a b i ↔ finiteLoss a b j := by
  obtain ⟨x,y,hf,he,_⟩ := h
  exact and_congr (x.finite_iff v hf) (y.finite_iff v (he ▸ hf))

theorem step (h : Matched a b i j) (v : Vacuum Ω) (z : ι × κ) (hi : finiteLoss a b i) :
    Step (spatialGain Ω) (measured a b z i) (measured a b z j) := by
  obtain ⟨x,y,hf,he,ht⟩ := h
  exact ⟨_, _, x.part, y.part,
    a.measures v z.1 x.side x.grow x.same (.inl hi.1) (x.finite_total v hf),
    b.measures v z.2 y.side y.grow y.same (.inl hi.2) (y.finite_total v (he ▸ hf)),
    hf, he, ht⟩

theorem finite_along (h : Relation.EqvGen (Matched a b) i j) (v : Vacuum Ω) :
    finiteLoss a b i ↔ finiteLoss a b j := by
  induction h with
  | rel _ _ h => exact h.finite v
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem chain (h : Relation.EqvGen (Matched a b) i j) (v : Vacuum Ω) (z : ι × κ)
    (hi : finiteLoss a b i) :
    Relation.EqvGen (Step (spatialGain Ω)) (measured a b z i) (measured a b z j) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.step v z hi)
  | refl => exact .refl _
  | symm _ _ h ih => exact .symm _ _ (ih ((finite_along h v).mpr hi))
  | trans _ _ _ h _ ih₁ ih₂ =>
    exact .trans _ _ _ (ih₁ hi) (ih₂ ((finite_along h v).mp hi))

end Matched
end UniqueCFT.Entropy.PulseWord.Algebra
end
