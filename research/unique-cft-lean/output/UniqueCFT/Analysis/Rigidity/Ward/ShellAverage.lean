module

public import UniqueCFT.Analysis.Rigidity.Ward.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalized finite differences preserve uniform geometric errors.
An entire family of nonresonant channels can therefore be removed
with the same shifts at every external configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Set Filter

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set X} {u v : X → ℕ → V} {C r : ℝ}

theorem average_geometric (l : List ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖u x n‖ ≤ C*r^n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖average l (u x) n‖ ≤ D*r^n := by
  induction l generalizing C u with
  | nil => exact ⟨C,hC,h⟩
  | cons q l ih =>
    simp only [average_cons]
    refine ih (u := fun x => (1-q)⁻¹ • difference q (u x)) (C := ‖(1-q)⁻¹‖*(C*r+‖q‖*C))
      (by positivity) ?_
    filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n hn hn' x hx
    rw [Pi.smul_apply,difference_apply,norm_smul]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (d := ‖q‖*(C*r^n)) (hn' x hx) ?_)) (norm_nonneg _)).trans_eq ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg _)
    rw [pow_succ]
    ring

variable {ι : Type*} {s : Finset ι} {q : ι → ℝ} {m : ι → ℕ} {l : List ℝ}
    {U : ι → X → ℕ → V}

theorem Window.geometric (hl : Window s q m l) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hU : ∀ i ∈ s, ∀ x ∈ S, Order (q i) (m i) (U i x))
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖u x n - ∑ i ∈ s, U i x n‖ ≤ C*r^n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖average l (u x) n‖ ≤ D*r^n := by
  have hb : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ‖(u x - ∑ i ∈ s, U i x) n‖ ≤ C*r^n := by
    simpa only [Pi.sub_apply,Finset.sum_apply] using h
  obtain ⟨D,hD,hd⟩ := average_geometric l (u := fun x => u x - ∑ i ∈ s, U i x) hr hC hb
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with n hn x hx
  have he := hl.sum_removed (u := fun i => U i x) (fun i hi => hU i hi x hx)
  simpa only [map_sub,he,sub_zero] using hn x hx

end UniqueCFT.Rigidity.Ward
end
