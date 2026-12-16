module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Single
public import UniqueCFT.Entropy.Inner.Rectangle.Clip
import Mathlib.Tactic.Linarith

/-! One cut across the exterior wing. Its guard lies in the
complement of both wings and the conditioning region. After the
record is restored only the part on the near side of the band
and its guard contribute to the disk contact. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Partition Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U A B V K G E P Q J : Finset ι} {e : ℝ}

/-- The active wing A and its conditioner B do not have to be trimmed. -/
structure Cut (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (A B V K G E : Finset ι) (e : ℝ) : Prop where
  active : A ⊆ U
  base : B ⊆ U
  side : V ⊆ U
  apart : Disjoint V (A ∪ B)
  keep : K ⊆ V
  guard : G ⊆ U \ (V ∪ A ∪ B)
  band : E ⊆ K
  guard_cost : Budget U S G (A ∪ B) e
  band_cost : Budget U S E (U \ (G ∪ V)) e
  remote : Budget U S (V \ K) ((K \ E) ∪ A ∪ B) e

theorem Cut.trim (h : Law U S) (c : Cut U S A B V K G E e) :
    cmi (S ∅) A B V ≤ cmi (S ∅) A B (K ∪ G) + 4*e := by
  have hu := c.active
  have hb := c.base
  have hv := c.side
  have hk := c.keep
  have hg := c.guard
  have hd := c.apart
  have he := c.band
  have hx : A ⊆ U \ (G ∪ E) := by grind [disjoint_left]
  have hy : B ⊆ U \ (G ∪ E) := by grind [disjoint_left]
  have hz : V ⊆ U \ G := by grind
  have hG : G ⊆ U := hg.trans sdiff_subset
  have hE := he.trans (hk.trans hv)
  have h₁ := h.conditional_exterior (empty_subset U) (E := G)
    (by simpa using hG) (A := V) (B := A) (J := B) (by simpa using hz)
    (by grind) (by grind)
  have h₂ := h.conditional_through hG (E := E) (he.trans (hk.trans hz))
    (A := V \ E) (by grind) hx hy (hd.mono_left sdiff_subset)
  have h₃ := h.conditional_trim (union_subset hG hE)
    (A := K \ E) (E := V \ K) (B := A) (J := B) c.remote.disjoint
  have h₄ := h.conditional_restore (empty_subset U) (E := G ∪ E)
    (by simpa using union_subset hG hE) (A := K \ E) (by grind)
    (B := A) (J := B) (by simpa using hx) (by simpa using hy)
  have h₅ := c.guard_cost.bound ∅ (empty_subset _)
  have h₆ := c.band_cost.bound G hG
  have h₇ := c.remote.bound (G ∪ E) (union_subset hG hE)
  simp only [empty_union,sdiff_empty] at h₁ h₄ h₅
  rw [sdiff_union_of_subset (he.trans hk),
    show (U \ (G ∪ E)) \ (V \ E) = U \ (G ∪ V) by ext; grind] at h₂
  rw [show K \ E ∪ (V \ K) = V \ E by ext; grind] at h₃
  rw [show K \ E ∪ (G ∪ E) = K ∪ G by ext; grind] at h₄
  rw [show E \ G = E by ext; grind,show (U \ (G ∪ V)) \ G = U \ (G ∪ V)
    by ext; grind] at h₆
  rw [show (V \ K) \ (G ∪ E) = V \ K by ext; grind,
    show (K \ E ∪ A ∪ B) \ (G ∪ E) = K \ E ∪ A ∪ B by ext; grind] at h₇
  rw [cmi_symm _ A, cmi_symm _ A]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem Cut.contact (h : Law U S) (c : Cut U S A B V K G E e)
    (ha : A ⊆ P) (hv : K ∪ G ⊆ Q) (hj : J ⊆ B)
    (hb : B ⊆ P ∪ Q ∪ J) (hd : Disjoint P Q) :
    cmi (S ∅) A B V ≤ cmi (S ∅) P J Q + 4*e :=
  (c.trim h).trans (add_le_add
    (Inner.Polygon.Rectangle.move_condition (h.submodular ∅ (empty_subset _)) ha hv hj hb hd)
    le_rfl)

end UniqueCFT.Entropy.Sweep.Anchor
