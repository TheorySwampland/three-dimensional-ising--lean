module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Basic.Real.Basic

/-!
# Four functions on different edge domains

Extend each weight by zero outside its support. This allows the same
inequality to compare expectations and ratios of partition functions on
nested induced graphs.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

variable {E : Type} [Fintype E] [DecidableEq E]

private lemma sum_restrict_powerset (D : Finset E) (f : Finset E → ℝ) :
    (∑ B ∈ D.powerset, f B) = ∑ B, if B ⊆ D then f B else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext B
  simp

omit [Fintype E] in
private lemma restrict_powerset_nonneg (D : Finset E) {f : Finset E → ℝ} (hf : 0 ≤ f) :
    0 ≤ (fun B => if B ⊆ D then f B else 0) := by
  intro B
  change 0 ≤ if B ⊆ D then f B else 0
  split
  · exact hf B
  · exact le_rfl

/-- The four-functions inequality with different nested supports. Only
the lattice inequalities inside the supports are needed. -/
lemma four_functions_powerset {D D' : Finset E} (hD : D ⊆ D')
    (f₁ f₂ f₃ f₄ : Finset E → ℝ) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂)
    (h₃ : 0 ≤ f₃) (h₄ : 0 ≤ f₄)
    (h : ∀ B ⊆ D, ∀ C ⊆ D', f₁ B * f₂ C ≤ f₃ (B ∩ C) * f₄ (B ∪ C)) :
    (∑ B ∈ D.powerset, f₁ B) * (∑ C ∈ D'.powerset, f₂ C) ≤
      (∑ B ∈ D.powerset, f₃ B) * (∑ C ∈ D'.powerset, f₄ C) := by
  simp only [sum_restrict_powerset]
  refine four_functions_theorem_univ _ _ _ _
    (restrict_powerset_nonneg D h₁) (restrict_powerset_nonneg D' h₂)
    (restrict_powerset_nonneg D h₃) (restrict_powerset_nonneg D' h₄) ?_
  intro B C
  have hn := mul_nonneg (restrict_powerset_nonneg D h₃ (B ⊓ C))
    (restrict_powerset_nonneg D' h₄ (B ⊔ C))
  by_cases hb : B ⊆ D
  · by_cases hc : C ⊆ D'
    · have hi : B ⊓ C ⊆ D := Finset.Subset.trans Finset.inter_subset_left hb
      have hu : B ⊔ C ⊆ D' := Finset.union_subset (Finset.Subset.trans hb hD) hc
      rw [ite_eq_left hb, ite_eq_left hc, ite_eq_left hi, ite_eq_left hu]
      exact h B hb C hc
    · rw [ite_eq_right hc, mul_zero]
      exact hn
  · rw [ite_eq_right hb, zero_mul]
    exact hn

/-- Increasing nonnegative observations are ordered by Holley's lattice
condition, before dividing by the normalizers. -/
lemma holley_powerset {D D' : Finset E} (hD : D ⊆ D')
    {f g : Finset E → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ B ⊆ D, ∀ C ⊆ D', f B * g C ≤ f (B ∩ C) * g (B ∪ C))
    {F : Finset E → ℝ} (hn : 0 ≤ F) (hm : Monotone F) :
    (∑ B ∈ D.powerset, f B * F B) * (∑ C ∈ D'.powerset, g C) ≤
      (∑ B ∈ D.powerset, f B) * (∑ C ∈ D'.powerset, g C * F C) := by
  refine four_functions_powerset hD (f * F) g f (g * F)
    (fun B => mul_nonneg (hf B) (hn B)) hg hf (fun B => mul_nonneg (hg B) (hn B)) ?_
  intro B hb C hc
  simp only [Pi.mul_apply]
  rw [mul_right_comm, ← mul_assoc]
  exact mul_le_mul (h B hb C hc) (hm Finset.subset_union_left)
    (hn B) (mul_nonneg (hf _) (hg _))

end UniqueCFT.Mixing

end
