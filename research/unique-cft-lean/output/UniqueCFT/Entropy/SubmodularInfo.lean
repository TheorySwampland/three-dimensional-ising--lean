module

public import UniqueCFT.Entropy.Submodular
import Mathlib.Tactic.Ring

/-! Conditional mutual information of finite regions. The conditioning
region may include parts of either wing. -/

@[expose] public section
namespace UniqueCFT.Entropy

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ}
    {A B C D U : Finset ι}

/-- Mutual information between A and C conditioned on B. -/
def cmi (S : Finset ι → ℝ) (A B C : Finset ι) : ℝ :=
  S (A ∪ B) + S (B ∪ C) - S B - S (A ∪ B ∪ C)

/-- Entropies of complementary regions in a pure state agree. -/
def PureOn (S : Finset ι → ℝ) (U : Finset ι) : Prop :=
  ∀ A B, Disjoint A B → A ∪ B = U → S A = S B

theorem cmi_symm (S : Finset ι → ℝ) (A B C : Finset ι) :
    cmi S A B C = cmi S C B A := by
  unfold cmi
  rw [union_comm C B, union_comm B A, show A ∪ B ∪ C = B ∪ C ∪ A by ac_rfl, add_comm]

/-- The exact chain rule needs no assumptions of additivity or disjointness. -/
theorem cmi_chain (S : Finset ι → ℝ) (A B C D : Finset ι) :
    cmi S A B (C ∪ D) = cmi S A B C + cmi S A (B ∪ C) D := by
  simp only [cmi, union_assoc]
  ring

/-- A root increment drops by the conditional information of the added block. -/
theorem cmi_singleton (S : Finset ι → ℝ) (i : ι) (B C : Finset ι) :
    cmi S {i} B C = increment S i B - increment S i (B ∪ C) := by
  simp only [cmi, singleton_union, insert_union, increment]
  ring

/-- Strong subadditivity applies whenever the unconditioned wings do not overlap. -/
theorem Submodular.cmi_nonneg (h : Submodular S) (hd : A ∩ C ⊆ B) :
    0 ≤ cmi S A B C := by
  have h₁ : (A ∪ B) ∩ (B ∪ C) = B := by
    ext i
    simp only [mem_inter, mem_union]
    exact ⟨fun h' => h'.1.elim (fun ha => h'.2.elim id (fun hc => hd (mem_inter.mpr ⟨ha,hc⟩))) id,
      fun hb => ⟨Or.inr hb, Or.inl hb⟩⟩
  have h₂ : (A ∪ B) ∪ (B ∪ C) = A ∪ B ∪ C := by ext; simp
  have hs := h (A ∪ B) (B ∪ C)
  rw [h₁, h₂] at hs
  unfold cmi
  exact sub_nonneg.mpr (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hs))

theorem Submodular.cmi_nonneg_of_disjoint (h : Submodular S) (hd : Disjoint A C) :
    0 ≤ cmi S A B C := by
  apply h.cmi_nonneg
  intro i hi
  obtain ⟨ha,hc⟩ := mem_inter.mp hi
  exact (disjoint_left.mp hd ha hc).elim

theorem Submodular.cmi_mono_right (h : Submodular S) (hCD : C ⊆ D) (hd : A ∩ D ⊆ B) :
    cmi S A B C ≤ cmi S A B D := by
  have he := cmi_chain S A B C D
  rw [union_eq_right.mpr hCD] at he
  rw [he]
  exact le_add_of_nonneg_right (h.cmi_nonneg (hd.trans subset_union_left))

theorem Submodular.cmi_mono_left (h : Submodular S) (hAD : A ⊆ D) (hd : D ∩ C ⊆ B) :
    cmi S A B C ≤ cmi S D B C := by
  rw [cmi_symm S A, cmi_symm S D]
  rw [inter_comm] at hd
  exact h.cmi_mono_right hAD hd

/-- Monotonicity in both wings, with exactly the same conditioning region. -/
theorem Submodular.cmi_mono (h : Submodular S) {A' C' : Finset ι}
    (hA : A ⊆ A') (hC : C ⊆ C') (hd : Disjoint A' C') :
    cmi S A B C ≤ cmi S A' B C' := by
  have hm : A' ∩ C' ⊆ B := by
    intro i hi
    obtain ⟨ha,hc⟩ := mem_inter.mp hi
    exact (disjoint_left.mp hd ha hc).elim
  exact (h.cmi_mono_left hA ((inter_subset_inter (Subset.refl A') hC).trans hm)).trans
    (h.cmi_mono_right hC hm)

/-- Enlarging the conditioning region is paid for by its chain increment.
In particular, a small total information controls the conditional summand. -/
theorem Submodular.cmi_le_chain (h : Submodular S) (hd : A ∩ C ⊆ B) :
    cmi S A (B ∪ C) D ≤ cmi S A B (C ∪ D) := by
  rw [cmi_chain]
  exact le_add_of_nonneg_left (h.cmi_nonneg hd)

/-- Duality exchanges the two conditioning regions of a four-part pure state. -/
theorem PureOn.cmi_dual (h : PureOn S U)
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D)
    (hu : A ∪ B ∪ C ∪ D = U) : cmi S A B C = cmi S A D C := by
  have h₁ : S (A ∪ B) = S (D ∪ C) := h _ _
    (by simp only [disjoint_union_left, disjoint_union_right]; exact ⟨⟨had,hbd⟩, hac,hbc⟩)
    (by rw [← hu]; ac_rfl)
  have h₂ : S (B ∪ C) = S (A ∪ D) := h _ _
    (by simp only [disjoint_union_left, disjoint_union_right]; exact ⟨⟨hab.symm,hac.symm⟩, hbd,hcd⟩)
    (by rw [← hu]; ac_rfl)
  have h₃ : S B = S (A ∪ D ∪ C) := h _ _
    (by simp only [disjoint_union_right]; exact ⟨⟨hab.symm,hbd⟩, hbc⟩)
    (by rw [← hu]; ac_rfl)
  have h₄ : S (A ∪ B ∪ C) = S D := h _ _
    (by simp only [disjoint_union_left]; exact ⟨⟨had,hbd⟩, hcd⟩) hu
  unfold cmi
  rw [h₁, h₂, h₃, h₄]
  ring

end UniqueCFT.Entropy
