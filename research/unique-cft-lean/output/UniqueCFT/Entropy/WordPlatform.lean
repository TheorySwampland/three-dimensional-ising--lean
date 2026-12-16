module

public import UniqueCFT.Entropy.WordExterior
import Mathlib.Tactic.Linarith

/-!
# Localization of the one-sided charge

Inside a segment one can remove a small rectangle containing a change of
height and read the remaining algebra as a second test. The charge then
splits into a rectangular opening charge and a term involving only the
segment and this remaining algebra. The comparisons below keep the two
geometric inputs explicit.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Gain H} {w w' : Wedge G}

/-- The part of the segment outside the local rectangle. -/
structure Opening (w : Wedge G) where
  rest : VonNeumannAlgebra H
  outside : Apart w.U₁ rest
  separate : Apart (join w.B (join w.L w.R)) rest
  test : G.test rest
  test_all : G.test (join w.B (join w.L w.R))

namespace Opening

variable (o : Opening w)

/-- The charge with the full remainder joined to the external test. -/
def rectangle : ℝ≥0∞ :=
  G.fee w.U₀ w.U₁ (join (join w.B (join w.L w.R)) o.rest)

/-- The part measured on the remainder alone lives in the local segment. -/
def debit : ℝ≥0∞ := G.fee w.A₀.commutant w.A₁.commutant o.rest

theorem split (h : G.Chain) : o.rectangle = w.total + o.debit := by
  have e₀ : w.A₀.commutant = join w.U₀ (join w.B (join w.L w.R)) := by
    rw [w.segment₀, cap, VonNeumannAlgebra.commutant_commutant, join_assoc]
  have e₁ : w.A₁.commutant = join w.U₁ (join w.B (join w.L w.R)) := by
    rw [w.segment₁, cap, VonNeumannAlgebra.commutant_commutant, join_assoc]
  unfold rectangle Wedge.total debit
  rw [e₀, e₁]
  exact h.split w.grow (w.opposite.join_right w.wedge_arms)
    o.outside o.separate o.test_all o.test

/-- Covariance for local terms is needed only on the observed inclusion. -/
structure Transport (o : Opening w) (o' : Opening w') where
  map : VonNeumannAlgebra H → VonNeumannAlgebra H
  initial : map w.A₀.commutant = w'.A₀.commutant
  final : map w.A₁.commutant = w'.A₁.commutant
  remainder : map o.rest = o'.rest
  preserve : ∀ P Q X, G.fee (map P) (map Q) (map X) = G.fee P Q X

theorem debit_eq {o : Opening w} {o' : Opening w'} (τ : o.Transport o') :
    o.debit = o'.debit := by
  unfold debit
  rw [← τ.preserve, τ.initial, τ.final, τ.remainder]

/-- The rectangle can be read on a common platform. A finite opening
charge suffices to cancel the local remainder. -/
theorem total_eq {o : Opening w} {o' : Opening w'} (h : G.Chain)
    (hf : o.rectangle ≠ ⊤) (hr : o.rectangle = o'.rectangle)
    (τ : o.Transport o') : w.total = w'.total := by
  have hd := (ENNReal.add_ne_top.mp ((o.split h) ▸ hf : w.total + o.debit ≠ ⊤)).2
  rw [o.split h, o'.split h, ← debit_eq τ] at hr
  exact le_antisymm ((ENNReal.add_le_add_iff_right hd).mp hr.le)
    ((ENNReal.add_le_add_iff_right hd).mp hr.ge)

end Opening

/-- A pair of contexts making the same elementary platform change. -/
def Step (G : Gain H) (s t : Reading × Reading) : Prop :=
  ∃ (w w' : Wedge G) (o : Opening w) (o' : Opening w'),
    w.Measures s.1 t.1 ∧ w'.Measures s.2 t.2 ∧ o.rectangle ≠ ⊤ ∧
    o.rectangle = o'.rectangle ∧ Nonempty (o.Transport o')

def contrast (s : Reading × Reading) : ℝ := s.1.adjusted - s.2.adjusted

theorem Step.invariant {s t : Reading × Reading} (hs : Step G s t)
    (h : G.Chain) (hd : G.Dual) : contrast s = contrast t := by
  obtain ⟨w, w', o, o', hm, hm', hf, hr, ⟨τ⟩⟩ := hs
  have e := hm.difference h hd
  rw [Opening.total_eq h hf hr τ] at e
  unfold contrast
  linarith only [e, hm'.difference h hd]

/-- Any finite number of elementary changes, in either direction, preserves
the difference between placements. -/
theorem invariant_chain {s t : Reading × Reading} (h : G.Chain) (hd : G.Dual)
    (hs : Relation.EqvGen (Step G) s t) : contrast s = contrast t := by
  induction hs with
  | rel _ _ he => exact he.invariant h hd
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end UniqueCFT.Entropy.PulseWord.Algebra
end
