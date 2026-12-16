module

public import UniqueCFT.Entropy.Pulse.Approximation
public import UniqueCFT.Entropy.WordSpatial
public import UniqueCFT.Geometry.Wedge.Net
import Mathlib.Tactic.Linarith

/-!
# Passing the price of a local change to the limit

A chain of small rectangular changes need only approximate the two
endpoints in the attached charge. Finiteness propagates in either
direction, and an ordered pair of limiting shapes has an exact price.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ}
    {a : Placement r} {b : Placement s}

namespace Placement

variable {i j : ι} {ε : ℝ}

theorem Near.finite (h : a.Near i j ε) (v : Vacuum Ω) : a.loss i ≠ ⊤ ↔ a.loss j ≠ ⊤ := by
  obtain ⟨t,hi,hj,he⟩ := h
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp (ne_top_of_lt he)
  exact (a.finite_iff v hi h₁).symm.trans (a.finite_iff v hj h₂)

theorem expense_finite (a : Placement r) (v : Vacuum Ω) (hij : i ≤ j)
    (hi : a.loss i ≠ ⊤) : a.expense i j ≠ ⊤ := by
  rw [a.loss_add v hij] at hi
  exact ENNReal.add_ne_top.mpr ⟨r.finite hij,(ENNReal.add_ne_top.mp hi).2⟩

theorem price (a : Placement r) (v : Vacuum Ω) (z : ι) (hij : i ≤ j)
    (hi : a.loss i ≠ ⊤) :
    (a.reading z i).adjusted - (a.reading z j).adjusted = (a.expense i j).toReal := by
  rw [a.loss_add v hij] at hi
  obtain ⟨hj,hc⟩ := ENNReal.add_ne_top.mp hi
  simp only [Reading.adjusted, reading, a.loss_add v hij, r.signed_add v z hij,
    RailFamily.cost, expense, ENNReal.toReal_add hj hc, ENNReal.toReal_add (r.finite hij) hc]
  linarith

end Placement

namespace LocalAlterations

variable {i j : ι × κ}

theorem finite (h : LocalAlterations a b i j) (v : Vacuum Ω) :
    finiteLoss a b i ↔ finiteLoss a b j := by
  obtain ⟨x,y,hi,hi',hj,hj',hc⟩ := h 1 one_pos
  exact (and_congr (hi.finite v) (hi'.finite v)).trans ((Matched.finite_along hc v).trans
    (and_congr (hj.finite v) (hj'.finite v)).symm)

theorem price (h : LocalAlterations a b i j) (v : Vacuum Ω)
    (hi : finiteLoss a b i) (h₁ : i.1 ≤ j.1) (h₂ : i.2 ≤ j.2) :
    a.expense i.1 j.1 = b.expense i.2 j.2 := by
  have h₀ := (h.approximates v i hi ((h.finite v).mp hi)).invariant v.chain v.dual
  simp only [contrast, measured] at h₀
  rw [← ENNReal.ofReal_toReal (a.expense_finite v h₁ hi.1),
    ← ENNReal.ofReal_toReal (b.expense_finite v h₂ hi.2),
    ← a.price v i.1 h₁ hi.1, ← b.price v i.2 h₂ hi.2]
  apply congrArg ENNReal.ofReal
  linarith only [h₀]

end LocalAlterations

open Geometry.Wedge

/-- The algebra of the empty region remains fixed under every change
of frame. Its only use is for the *entire* limiting change, after the
small openings have already been compared. -/
structure EmptyTest (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  alg : VonNeumannAlgebra H
  factor : Factor alg
  least : ∀ A, alg ≤ A

def EmptyTest.of_net (N : Net H) (h : Approximable (N.alg ∅)) : EmptyTest H where
  alg := N.alg ∅
  factor := by
    obtain ⟨S,hs⟩ := h
    have he : N.alg ∅ = S 0 := le_antisymm
      (N.generate ∅ _ isOpen_empty fun _ hp => False.elim hp) (hs.subset _)
    exact he.symm ▸ hs.factor 0
  least A := N.generate ∅ A isOpen_empty fun _ hp => False.elim hp

theorem EmptyTest.fixed (z : EmptyTest H) (u : Motion H) : conjugate u z.alg = z.alg :=
  le_antisymm (conjugate_le.mpr (z.least _)) (z.least _)

theorem EmptyTest.join (z : EmptyTest H) (A : VonNeumannAlgebra H) :
    Algebra.join A z.alg = A :=
  le_antisymm (join_le.mpr ⟨le_rfl,z.least _⟩) (le_join_left _ _)

variable [TopologicalSpace.SeparableSpace H]

def Wedge.complete (w : Wedge (spatialGain Ω)) (v : Vacuum Ω)
    (z : EmptyTest H) (hd : Cyclic w.D Ω) : Opening w where
  rest := z.alg
  outside := Apart.symm (z.least _)
  separate := Apart.symm (z.least _)
  test := Or.inl z.factor
  test_all := by
    have h₁ : w.A₁ ≤ (join w.B (join w.L w.R)).commutant := by
      rw [w.segment₁, cap, join_assoc]
      exact anti (le_join_right _ _)
    exact spatial_test_join v.unit w.test_fixed w.test_arms w.fixed_arms
      (hd.mono (w.left_disk.trans h₁))

theorem Wedge.rectangle_complete (w : Wedge (spatialGain Ω)) (v : Vacuum Ω)
    (z : EmptyTest H) (hd : Cyclic w.D Ω) : (w.complete v z hd).rectangle = w.total := by
  rw [Opening.rectangle, show (w.complete v z hd).rest = z.alg from rfl, z.join]
  rfl

variable {i j : ι × κ}

/-- Exact synchronization of the limiting moves. This permits separate
meshes for the upper and lower rails. The local shapes, including both
end disks, must still have the specified geometric identification. -/
theorem LocalAlterations.matched (h : LocalAlterations a b i j) (v : Vacuum Ω)
    (z : EmptyTest H) (ha : Cyclic a.start Ω) (hb : Cyclic b.start Ω)
    (hi : finiteLoss a b i) (side : Bool) (h₁ : i.1 ≤ j.1) (h₂ : i.2 ≤ j.2)
    (e₁ : r.moving (!side) i.1 = r.moving (!side) j.1)
    (e₂ : s.moving (!side) i.2 = s.moving (!side) j.2)
    (u : Motion H) (hu : u Ω = Ω)
    (h₀ : conjugate u (a.segment i.1) = b.segment i.2)
    (h₃ : conjugate u (a.segment j.1) = b.segment j.2) : Matched a b i j := by
  have hf := a.expense_finite v h₁ hi.1
  have he := h.price v hi h₁ h₂
  rw [a.expense_move v side h₁ e₁] at hf he
  rw [b.expense_move v side h₂ e₂] at he
  let w := a.wedge side h₁ e₁
  let w' := b.wedge side h₂ e₂
  let x : Alteration a i.1 j.1 := ⟨side,h₁,e₁,w.complete v z ha⟩
  let y : Alteration b i.2 j.2 := ⟨side,h₂,e₂,w'.complete v z hb⟩
  have ex : x.part.rectangle = w.total := w.rectangle_complete v z ha
  have ey : y.part.rectangle = w'.total := w'.rectangle_complete v z hb
  exact Matched.of_motion v x y (fun ht => hf (ex.symm.trans ht)) (ex.trans (he.trans ey.symm)) u hu
    h₀ h₃ (z.fixed u)

end UniqueCFT.Entropy.PulseWord.Algebra
end
