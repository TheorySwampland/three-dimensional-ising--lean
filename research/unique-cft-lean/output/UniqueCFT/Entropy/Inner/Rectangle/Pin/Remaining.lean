module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Single

/-! Conditional information of the two pieces that remain unmeasured
after a record set. Keeping the conditioner explicit makes the same
estimates available at each stage of the two-sided construction. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z E A B J G A' : Finset ι} {e : ℝ}

def pending (S : Finset ι → Finset ι → ℝ) (A J B Z : Finset ι) :=
  cmi (S Z) (A \ Z) J (B \ Z)

theorem pending_symm (S : Finset ι → Finset ι → ℝ) (A J B Z : Finset ι) :
    pending S A J B Z = pending S B J A Z := cmi_symm _ _ _ _

@[simp] theorem pending_empty (S : Finset ι → Finset ι → ℝ) (A J B : Finset ι) :
    pending S A J B ∅ = cmi (S ∅) A J B := by simp [pending]

namespace Law

variable (h : Law U S)
include h

theorem pending_guard (hZ : Z ⊆ U) (hJ : J ⊆ U \ Z)
    (hA : A ⊆ U) (hB : B ⊆ U) (hG : G ⊆ U \ (A ∪ B ∪ J))
    (hc : Budget U S G (B ∪ J) e) :
    pending S A J B Z ≤ pending S A J B (Z ∪ G) + e := by
  have hg : Z ∪ G \ Z = Z ∪ G := by ext; grind
  have he := h.conditional_exterior hZ (show G \ Z ⊆ U \ Z by grind)
    (show A \ Z ⊆ U \ (Z ∪ G \ Z) by rw [hg]; grind (ematch := 8))
    (show B \ Z ⊆ U \ (Z ∪ G \ Z) by rw [hg]; grind (ematch := 8))
    (show J ⊆ U \ (Z ∪ G \ Z) by rw [hg]; grind)
  rw [hg,
    show B \ Z ∪ J = (B ∪ J) \ Z by ext; grind] at he
  rw [pending,pending,show A \ (Z ∪ G) = A \ Z by ext; grind,
    show B \ (Z ∪ G) = B \ Z by ext; grind]
  exact he.trans (add_le_add le_rfl (hc.bound Z hZ))

theorem pending_cut (hZ : Z ⊆ U) (hJ : J ⊆ U \ Z)
    (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A (B ∪ J))
    (hG : G ⊆ Z) (hE : E ⊆ A) (hc : Budget U S E (U \ (G ∪ A)) e) :
    pending S A J B Z ≤ pending S A J B (Z ∪ E) + 2*e := by
  have he := h.conditional_through hZ (show E \ Z ⊆ U \ Z by grind)
    (show A \ (Z ∪ E) ⊆ U \ (Z ∪ E \ Z) by grind)
    (show B \ Z ⊆ U \ (Z ∪ E \ Z) by grind [Finset.disjoint_left])
    (show J ⊆ U \ (Z ∪ E \ Z) by grind [Finset.disjoint_left])
    (by grind [Finset.disjoint_left])
  rw [show Z ∪ E \ Z = Z ∪ E by ext; grind,
    show A \ (Z ∪ E) ∪ E \ Z = A \ Z by ext; grind,
    show (U \ (Z ∪ E)) \ (A \ (Z ∪ E)) = (U \ (G ∪ A)) \ Z by ext; grind] at he
  rw [pending,pending,show B \ (Z ∪ E) = B \ Z by ext; grind [Finset.disjoint_left]]
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc.bound Z hZ) zero_le_two))

theorem pending_restore (hZ : Z ⊆ U) (hJ : J ⊆ U \ Z)
    (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A (B ∪ J)) (hE : E ⊆ A) :
    pending S A J B (Z ∪ E) ≤ pending S A J B Z := by
  have he := h.conditional_restore hZ (show E \ Z ⊆ U \ Z by grind)
    (show A \ (Z ∪ E) ⊆ U \ (Z ∪ E \ Z) by grind)
    (show B \ Z ⊆ U \ (Z ∪ E \ Z) by grind [Finset.disjoint_left])
    (show J ⊆ U \ (Z ∪ E \ Z) by grind [Finset.disjoint_left])
  rw [show Z ∪ E \ Z = Z ∪ E by ext; grind,
    show A \ (Z ∪ E) ∪ E \ Z = A \ Z by ext; grind] at he
  rw [pending,pending,show B \ (Z ∪ E) = B \ Z by ext; grind [Finset.disjoint_left]]
  exact he

theorem pending_trim (hZ : Z ⊆ U) (hJ : J ⊆ U \ Z) (ha : A' ⊆ A)
    (hE : E ⊆ Z) (hc : Budget U S (A \ A') ((A' \ E) ∪ B ∪ J) e) :
    pending S A J B Z ≤ pending S A' J B Z + e := by
  have hd := hc.disjoint
  have he := h.conditional_trim (A := A' \ Z) (B := B \ Z) (J := J) (E := (A \ A') \ Z)
    hZ (by grind [Finset.disjoint_left])
  rw [show A' \ Z ∪ (A \ A') \ Z = A \ Z by ext; grind,
    show A' \ Z ∪ B \ Z ∪ J = (A' \ E ∪ B ∪ J) \ Z by ext; grind] at he
  exact he.trans (add_le_add le_rfl (hc.bound Z hZ))

end Law
end UniqueCFT.Entropy.Partition
