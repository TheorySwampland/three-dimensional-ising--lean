module

public import UniqueCFT.Analysis.Rigidity.Profile.WeightedSum
public import UniqueCFT.Analysis.Rigidity.Profile.Remove
import Mathlib.Tactic.Positivity

/-! After the mesh approximation, the outer weight on the continuous
side can be removed. Only the large-distance bound is needed in
addition to separated regularity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {χ ζ : Vector → ℝ}
    {r s c : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.exterior_sum (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (A d p : ℕ) (hd : 0 < d) (hc : 0 < c) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ n, 0 < n → ∀ (y : Grid (ι × Fin 3)) (ε S M : ℝ),
      let x := site b n y
      0 < ε → ε ≤ S → 0 ≤ M → (b:ℝ)^n ≤ ((b:ℝ)^n * ε)^d → s*S ≤ ((b:ℝ)^n)^A →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (separation ι).val x →
      (∀ z, S < ‖z‖ → ‖kernel b C f (extend x z)‖ ≤ M / ‖z‖^(3+c)) →
      Integrable (fun z => exterior χ x ε z • kernel b C f (extend x z)) ∧
      ‖(((b:ℝ)^n)^3)⁻¹ • (∑' z : Grid (Fin 3),
          truncate χ ζ x ε S (site b n z) • normalized C f n (extendGrid y z)) -
        ∫ z, exterior χ x ε z • kernel b C f (extend x z)‖ ≤
        K / ((b:ℝ)^n)^p + J*M/S^c := by
  obtain ⟨K,hK,hk⟩ := h.truncate_sum hχ hζ A d p hd
  obtain ⟨J,hJ,hj⟩ := h.remove hχ hζ hc
  refine ⟨K,J,hK,hJ,?_⟩
  intro n hn y ε S M x he hs hm hl ht hx hv hu
  have hp := he.trans_le hs
  have hr := zero_lt_one.trans_le hχ.radius
  have h₁ : ‖x‖ ≤ ((b:ℝ)^n)^A :=
    (le_add_of_nonneg_right (mul_nonneg hr.le he.le)).trans (hx.trans
      ((le_mul_of_one_le_left hp.le hζ.radius).trans ht))
  obtain ⟨hi,h₂⟩ := hj x ε S M he hp hm hx hv hu
  exact ⟨hi,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hk n hn y ε S he hs hl ht h₁ hv) h₂)⟩

end UniqueCFT.Rigidity.Profile
end
