module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! Conditional entropy on a finite set of observed sites. No sign is
assumed for a quantum entropy increment. -/

@[expose] public section
namespace UniqueCFT.Entropy

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ} {b : ℝ}
    {A B C : Finset ι} {i : ι}

/-- Strong subadditivity for the entropy of finite regions. -/
def Submodular (S : Finset ι → ℝ) : Prop :=
  ∀ A B, S (A ∩ B) + S (A ∪ B) ≤ S A + S B

/-- A bound on the absolute entropy increment of each site. -/
def SiteBound (S : Finset ι → ℝ) (b : ℝ) : Prop :=
  ∀ i A, |S (insert i A) - S A| ≤ b

/-- Lattice translations preserve the entropy of a joint region. -/
def TranslationInvariant [Add ι] (S : Finset ι → ℝ) : Prop :=
  ∀ (v : ι) A, S (A.image (fun i => i + v)) = S A

/-- The increment at site i in the presence of precisely the region A. -/
def increment (S : Finset ι → ℝ) (i : ι) (A : Finset ι) : ℝ :=
  S (insert i A) - S A

/-- Conditioning on more sites decreases the increment as long as
the site itself has not yet been observed. -/
theorem Submodular.increment_antitone (h : Submodular S)
    (hAB : A ⊆ B) (hi : i ∉ B) : increment S i B ≤ increment S i A := by
  have h' := h (insert i A) B
  rw [insert_inter_of_notMem hi, inter_eq_left.mpr hAB, insert_union, union_eq_right.mpr hAB] at h'
  unfold increment
  linarith

/-- Translating the conditioning region and the root together leaves the
increment unchanged. -/
theorem TranslationInvariant.increment_add [Add ι] (h : TranslationInvariant S)
    (v i : ι) (A : Finset ι) : increment S (i + v) (A.image (fun j => j + v)) = increment S i A := by
  unfold increment
  rw [← image_insert (fun j => j + v) i A, h v, h v]

/-- The entropy of an enlarged region differs by at most the
single-site bound times the number of sites added. -/
theorem SiteBound.abs_union_sub_le (h : SiteBound S b) (A B : Finset ι) :
    |S (A ∪ B) - S B| ≤ (A.card : ℝ) * b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [insert_union, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_sub_le _ (S (A ∪ B)) _).trans
      ((add_le_add (h i (A ∪ B)) ih).trans_eq (add_comm _ _))

theorem SiteBound.abs_sub_le_of_subset (h : SiteBound S b) (hAB : A ⊆ B) :
    |S B - S A| ≤ ((B \ A).card : ℝ) * b := by
  simpa only [sdiff_union_of_subset hAB] using h.abs_union_sub_le (B \ A) A

/-- Symmetric-difference bound for regions without any inclusion. -/
theorem SiteBound.abs_sub_le (h : SiteBound S b) (A B : Finset ι) :
    |S A - S B| ≤ (((A \ B).card : ℝ) + ((B \ A).card : ℝ)) * b := by
  have h₁ := h.abs_sub_le_of_subset (inter_subset_left (s₁ := A) (s₂ := B))
  have h₂ := h.abs_sub_le_of_subset (inter_subset_right (s₁ := A) (s₂ := B))
  have ha : A \ (A ∩ B) = A \ B := by ext; simp
  have hb : B \ (A ∩ B) = B \ A := by ext; simp
  rw [ha] at h₁
  rw [hb, abs_sub_comm] at h₂
  rw [add_mul]
  exact (_root_.abs_sub_le _ (S (A ∩ B)) _).trans (add_le_add h₁ h₂)

end UniqueCFT.Entropy
