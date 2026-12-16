module

public import UniqueCFT.Entropy.Inner.Rectangle.Region
public import UniqueCFT.Entropy.Partition.Record

/-! Restrict geometric regions to a common ambient set of sites.
All subsequent pinning operations are finite-set identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {ι : Type*} (U : Finset ι) (pos : ι → ℂ)
    {A B : Set ℂ} {x : ι}

open Classical in
def clip (A : Set ℂ) : Finset ι := U.filter fun i => pos i ∈ A

theorem mem_clip : x ∈ clip U pos A ↔ x ∈ U ∧ pos x ∈ A := by
  classical
  exact Finset.mem_filter

theorem sub (A : Set ℂ) : clip U pos A ⊆ U :=
  fun _ hi => ((mem_clip U pos).mp hi).1

theorem mono (h : A ⊆ B) : clip U pos A ⊆ clip U pos B := by
  intro i hi
  obtain ⟨hu,hx⟩ := (mem_clip U pos).mp hi
  exact (mem_clip U pos).mpr ⟨hu,h hx⟩

theorem disjoint (h : Disjoint A B) : Disjoint (clip U pos A) (clip U pos B) :=
  Finset.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp h
    ((mem_clip U pos).mp hx).2 ((mem_clip U pos).mp hy).2

variable [DecidableEq ι]

theorem clip_union (A B : Set ℂ) : clip U pos (A ∪ B) = clip U pos A ∪ clip U pos B := by
  ext i
  simp only [mem_clip,Set.mem_union,Finset.mem_union]
  tauto

theorem clip_sdiff (A B : Set ℂ) : clip U pos (A \ B) = clip U pos A \ clip U pos B := by
  ext i
  simp only [mem_clip,Set.mem_sdiff,Finset.mem_sdiff]
  tauto

theorem clip_compl (A : Set ℂ) : clip U pos Aᶜ = U \ clip U pos A := by
  ext i
  simp only [mem_clip,Set.mem_compl_iff,Finset.mem_sdiff]
  tauto

theorem move_condition {S : Finset ι → ℝ} (h : Submodular S) {P Q D A B J : Finset ι}
    (hp : P ⊆ A) (hq : Q ⊆ B) (hj : J ⊆ D) (hd : D ⊆ A ∪ B ∪ J) (hab : Disjoint A B) :
    cmi S P D Q ≤ cmi S A J B := by
  refine (h.cmi_mono hp hq hab).trans ?_
  have h₁ : A ∩ (D ∩ B) ⊆ J ∪ D ∩ A := by grind [Finset.disjoint_left]
  have h₂ : B ∩ (D ∩ A) ⊆ J := by grind [Finset.disjoint_left]
  have he : J ∪ D ∩ A ∪ D ∩ B = D := by ext; grind
  have hl := h.cmi_le_chain (D := B) h₁
  rw [he, Finset.union_eq_right.mpr Finset.inter_subset_right] at hl
  have hr := h.cmi_le_chain (D := A) h₂
  rw [Finset.union_eq_right.mpr Finset.inter_subset_right,cmi_symm S B,cmi_symm S B] at hr
  exact hl.trans hr

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
