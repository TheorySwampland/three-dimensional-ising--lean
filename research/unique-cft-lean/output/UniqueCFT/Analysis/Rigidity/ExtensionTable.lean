module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity

/-! Coordinatewise McShane extension for a bounded sequence of
finite tables. A single anchored table gives the uniform bound needed
for the extension at every point of the ambient space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set
open scoped NNReal ENNReal

variable {X : Type*} [PseudoMetricSpace X] {J : ℕ → Type*} [∀ n, Fintype (J n)]
    {D : Set X} {q : X} {K : ℝ≥0} {f : X → lp (fun n => J n → ℝ) ∞}

theorem extend_tables (hq : q ∈ D) (h : LipschitzOnWith K f D) :
    ∃ g : X → lp (fun n => J n → ℝ) ∞, LipschitzWith K g ∧ EqOn f g D := by
  have coord (n : ℕ) (j : J n) : LipschitzOnWith K (fun x => f x n j) D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    refine le_trans ?_ (lipschitzOnWith_iff_dist_le_mul.mp h x hx y hy)
    rw [dist_eq_norm,dist_eq_norm]
    exact (norm_le_pi_norm ((f x-f y) n) j).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (f x-f y) n)
  choose g hg he using fun n j => (coord n j).extend_real
  have hm (x : X) : Memℓp (fun n j => g n j x) ∞ := by
    apply memℓp_infty
    refine ⟨K * dist x q + ‖f q‖,forall_mem_range.mpr fun n => ?_⟩
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have hi := lipschitzWith_iff_dist_le_mul.mp (hg n j) x q
    rw [← he n j hq] at hi
    rw [← sub_add_cancel (g n j x) (f q n j)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [← dist_eq_norm]
    exact (norm_le_pi_norm (f q n) j).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (f q) n)
  let G : X → lp (fun n => J n → ℝ) ∞ := fun x => ⟨fun n j => g n j x,hm x⟩
  refine ⟨G,LipschitzWith.of_dist_le_mul fun x y => ?_,fun x hx => ?_⟩
  · rw [dist_eq_norm]
    apply lp.norm_le_of_forall_le (by positivity)
    intro n
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖g n j x - g n j y‖ ≤ _
    rw [← dist_eq_norm]
    exact lipschitzWith_iff_dist_le_mul.mp (hg n j) x y
  exact Subtype.ext (funext fun n => funext fun j => he n j hx)

end UniqueCFT.Rigidity
end
