module

public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Excising an interior slit separates the two wings at the cost of
two unconditional information terms. All complements here are taken
in the finite pure volume. -/

@[expose] public section
namespace UniqueCFT.Entropy.Half

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}
    {U V E A P H C D : Finset ι}

/-- The throughput of a sector A in a bounded square V, with the
buffer E providing the complementary side of the sweep. -/
def gain (S : Finset ι → ℝ) (A V E : Finset ι) :=
  S V - S (V \ A) + (S (E \ (V \ A)) - S (E \ V))

theorem gain_eq (hp : PureOn S U) (ha : A ⊆ V) (hv : V ⊆ E) (he : E ⊆ U) :
    gain S A V E = cmi S A (V \ A) (U \ E) := by
  have h₁ : S (V \ A ∪ U \ E) = S (E \ (V \ A)) :=
    hp _ _ (by rw [disjoint_left]; grind) (by ext; grind)
  have h₂ : S (V ∪ U \ E) = S (E \ V) :=
    hp _ _ (by rw [disjoint_left]; grind) (by ext; grind)
  rw [gain, cmi, union_sdiff_of_subset ha, h₁, h₂]
  ring

/-- Adding the two pieces of the remaining condition to the two
unconditioned wings can only increase the information. -/
theorem move_condition (hs : Submodular S) (ha : A ⊆ P) (hd : Disjoint P D)
    (hc : Disjoint P C) :
    cmi S A ((P \ A) ∪ D) C ≤ cmi S P ∅ (D ∪ C) := by
  have h₁ := hs.cmi_le_chain (A := A) (B := P \ A) (C := D) (D := C)
    (by grind [Finset.disjoint_left])
  apply h₁.trans
  rw [cmi_symm S A, cmi_symm S P]
  have h₂ := hs.cmi_le_chain (A := D ∪ C) (B := ∅) (C := P \ A) (D := A)
    (by grind [Finset.disjoint_left])
  rw [empty_union, sdiff_union_of_subset ha] at h₂
  exact h₂

theorem slit_charge (hs : Submodular S) (hp : PureOn S U) (hh : H ⊆ V)
    (hv : V ⊆ E) (he : E ⊆ U) :
    cmi S H (V \ H) (U \ E) ≤ cmi S H ∅ (U \ V) := by
  have hu : (E \ V) ∪ (U \ E) = U \ V := by ext; grind
  have ht : cmi S H (V \ H) (U \ E) = cmi S H (E \ V) (U \ E) := by
    apply hp.cmi_dual
    all_goals first | rw [disjoint_left]; grind | ext; grind
  rw [ht, ← hu]
  simpa only [empty_union] using hs.cmi_le_chain
    (A := H) (B := ∅) (C := E \ V) (D := U \ E)
    (by grind [Finset.disjoint_left])

theorem excision (hs : Submodular S) (hp : PureOn S U)
    (ha : A ⊆ P) (hP : P ⊆ V) (hh : H ⊆ V) (hv : V ⊆ E) (he : E ⊆ U)
    (hd : Disjoint P H) :
    gain S A V E ≤ cmi S P ∅ ((V \ (P ∪ H)) ∪ (U \ E)) + cmi S H ∅ (U \ V) := by
  let B := (P \ A) ∪ (V \ (P ∪ H))
  let C := U \ E
  have h₁ : B ∪ H = V \ A := by unfold B; ext; grind [Finset.disjoint_left]
  have h₂ : B ∪ A = V \ H := by unfold B; ext; grind [Finset.disjoint_left]
  have hC : Disjoint P C :=
    disjoint_sdiff_self_right.mono_left (hP.trans hv)
  have hD : Disjoint P (V \ (P ∪ H)) :=
    disjoint_sdiff_self_right.mono_left subset_union_left
  have hl : cmi S A B C ≤ cmi S P ∅ ((V \ (P ∪ H)) ∪ C) := move_condition hs ha hD hC
  have hr := slit_charge hs hp hh hv he
  have hm : 0 ≤ cmi S C B H :=
    hs.cmi_nonneg_of_disjoint (disjoint_sdiff_self_left.mono_right (hh.trans hv))
  have hi := cmi_chain S C B H A
  rw [h₁, union_comm H A, cmi_chain S C B A H, h₂, cmi_symm S C (V \ A) A,
    cmi_symm S C B A, cmi_symm S C (V \ H) H] at hi
  rw [gain_eq hp (ha.trans hP) hv he]
  change cmi S A (V \ A) C ≤ cmi S P ∅ ((V \ (P ∪ H)) ∪ C) + cmi S H ∅ (U \ V)
  change cmi S H (V \ H) C ≤ _ at hr
  linarith only [hi,hm,hl,hr]

end UniqueCFT.Entropy.Half
