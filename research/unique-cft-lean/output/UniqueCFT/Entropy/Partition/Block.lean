module

public import UniqueCFT.Entropy.Partition.Guard
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Partition after recording the through-cuts. On each block all records
inside its enlarged wings are kept locally. The remaining records are
charged to a separated information budget exactly once. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z A B P Q : Finset ι} {e : ℝ}

/-- Union of all blocks with index strictly below i. -/
def prior (A : ℕ → Finset ι) (i : ℕ) := (range i).biUnion A

@[simp] theorem prior_zero (A : ℕ → Finset ι) : prior A 0 = ∅ := by simp [prior]

theorem prior_succ (A : ℕ → Finset ι) (i : ℕ) :
    prior A (i + 1) = A i ∪ prior A i := by rw [prior, range_add_one, biUnion_insert]; rfl

theorem prior_subset {A : ℕ → Finset ι} {n : ℕ} (h : ∀ i < n, A i ⊆ U) :
    prior A n ⊆ U :=
  biUnion_subset.mpr fun i hi => h i (mem_range.mp hi)

namespace Law

variable (h : Law U S)
include h

/-- Keep precisely the records in P and Q. The cost of dropping all
others can be estimated in the ensemble with just the nearby records. -/
theorem localize (hZ : Z ⊆ U) (hA : A ⊆ U \ Z) (hB : B ⊆ U \ Z)
    (hP : A ⊆ P) (hQ : B ⊆ Q) (hd : Disjoint P Q)
    (hc : Budget U S (A ∪ B) (Z \ (P ∪ Q)) e) :
    info S Z A B ≤ info S ∅ P Q + e := by
  let X := Z ∩ P
  let Y := Z ∩ Q
  let F := Z \ (P ∪ Q)
  have hX : X ⊆ U := inter_subset_left.trans hZ
  have hY : Y ⊆ U \ X := by unfold X Y; grind [Finset.disjoint_left]
  have hXY : X ∪ Y ⊆ Z := union_subset inter_subset_left inter_subset_left
  have hz := hXY.trans hZ
  have he : X ∪ Y ∪ F = Z := by unfold X Y F; ext; grind
  have hF : F ⊆ U \ (X ∪ Y) := by unfold X Y F; grind
  have hb := h.forget hz hF (he.symm ▸ hA : A ⊆ U \ (X ∪ Y ∪ F))
    (he.symm ▸ hB : B ⊆ U \ (X ∪ Y ∪ F))
  rw [he, info_symm S (X ∪ Y) F] at hb
  have hf : info S (X ∪ Y) (A ∪ B) F ≤ e := by
    have ht := hc.bound _ hz
    change info S (X ∪ Y) ((A ∪ B) \ (X ∪ Y)) (F \ (X ∪ Y)) ≤ e at ht
    rwa [show (A ∪ B) \ (X ∪ Y) = A ∪ B by ext; grind,
      show F \ (X ∪ Y) = F by ext; grind] at ht
  have hy := h.local_record hX hY
    (show B ⊆ U \ (X ∪ Y) by grind) (show A ⊆ U \ (X ∪ Y) by grind)
  rw [info_symm S _ B, info_symm S _ (B ∪ Y)] at hy
  have hx := h.local_record (empty_subset U) (show X ⊆ U \ ∅ by simpa)
    (show A ⊆ U \ (∅ ∪ X) by grind) (show B ∪ Y ⊆ U \ (∅ ∪ X) by grind)
  rw [empty_union] at hx
  have hm := h.mono (empty_subset U) (union_subset hP (show X ⊆ P from inter_subset_right))
    (union_subset hQ (show Y ⊆ Q from inter_subset_right)) hd
  exact hb.trans (add_le_add (hy.trans (hx.trans hm)) hf)

/-- Subadditivity of the two one-sided entropies leaves one joint
information term between the new pair and all earlier pairs. -/
theorem split (hZ : Z ⊆ U) (hd : Disjoint (A ∪ B) (P ∪ Q)) :
    info S Z (A ∪ P) (B ∪ Q) ≤
      info S Z A B + info S Z P Q + info S Z (A ∪ B) (P ∪ Q) := by
  have ha := (h.submodular Z hZ) A P
  have hb := (h.submodular Z hZ) B Q
  rw [disjoint_iff_inter_eq_empty.mp (hd.mono subset_union_left subset_union_left), h.empty Z hZ]
    at ha
  rw [disjoint_iff_inter_eq_empty.mp (hd.mono subset_union_right subset_union_right), h.empty Z hZ]
    at hb
  simp only [h.info_eq hZ, show A ∪ P ∪ (B ∪ Q) = A ∪ B ∪ (P ∪ Q) by ac_rfl]
  linarith only [ha, hb]

/-- Partition the joint information after the common measurement. -/
theorem split_many (hZ : Z ⊆ U) {A B : ℕ → Finset ι} {n : ℕ}
    (ha : ∀ i < n, A i ⊆ U \ Z) (hb : ∀ i < n, B i ⊆ U \ Z)
    (hc : ∀ i < n, Budget U S (A i ∪ B i) (prior A i ∪ prior B i) e) :
    info S Z (prior A n) (prior B n) ≤
      ∑ i ∈ range n, info S Z (A i) (B i) + n * e := by
  induction n with
  | zero => simp [h.info_eq hZ, h.empty Z hZ]
  | succ n ih =>
    have ha' (i : ℕ) (hi : i < n) := ha i (Nat.lt_succ_of_lt hi)
    have hb' (i : ℕ) (hi : i < n) := hb i (Nat.lt_succ_of_lt hi)
    have h₁ := ih ha' hb' (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have h₂ := h.split hZ (hc n n.lt_succ_self).disjoint
    have h₃ := (hc n n.lt_succ_self).bound Z hZ
    have ht : A n ∪ B n ⊆ U \ Z := union_subset (ha n n.lt_succ_self) (hb n n.lt_succ_self)
    have hp : prior A n ∪ prior B n ⊆ U \ Z :=
      union_subset (prior_subset ha') (prior_subset hb')
    rw [show (A n ∪ B n) \ Z = A n ∪ B n by ext; grind,
      show (prior A n ∪ prior B n) \ Z = prior A n ∪ prior B n by ext; grind] at h₃
    rw [prior_succ, prior_succ, sum_range_succ, Nat.cast_succ]
    linarith only [h₁, h₂, h₃]

end Law
end UniqueCFT.Entropy.Partition
