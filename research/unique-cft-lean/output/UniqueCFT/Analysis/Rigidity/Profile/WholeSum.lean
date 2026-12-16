module

public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorSum
public import UniqueCFT.Analysis.Rigidity.Profile.OuterSum
import Mathlib.Tactic.Positivity

/-! Summation and integration with moving collision cutoffs and no
outer truncation. The lattice tail, mesh error and continuous tail
appear separately and may be estimated at different exponents. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {χ ζ : Vector → ℝ}
    {r s c e : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.whole_sum (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (A d p : ℕ) (hd : 0 < d) (hc : 0 < c) (he : 0 < e) :
    ∃ K J D : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ 0 ≤ D ∧ ∀ n, 0 < n →
      ∀ (y : Grid (ι × Fin 3)) (ε S M L : ℝ),
      let x := site b n y
      let H := (b:ℝ)^n
      0 < ε → ε ≤ S → 0 ≤ M → 0 ≤ L → 1 ≤ H*S → H ≤ (H*ε)^d → s*S ≤ H^A →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (separation ι).val x →
      (∀ z, S < ‖z‖ → ‖kernel b C f (extend x z)‖ ≤ M / ‖z‖^(3+c)) →
      (∀ z, H*S < ‖realPoint z‖ →
        ‖normalized C f n (extendGrid y z)‖ ≤ L / ‖realPoint z‖^(3+e)) →
      Integrable (fun z => exterior χ x ε z • kernel b C f (extend x z)) ∧
      Summable (fun z => exterior χ x ε (site b n z) • normalized C f n (extendGrid y z)) ∧
      ‖(H^3)⁻¹ • (∑' z : Grid (Fin 3),
          exterior χ x ε (site b n z) • normalized C f n (extendGrid y z)) -
        ∫ z, exterior χ x ε z • kernel b C f (extend x z)‖ ≤
        (H^3)⁻¹ * (D*L/(H*S)^e) + (K/H^p + J*M/S^c) := by
  obtain ⟨K,J,hK,hJ,hk⟩ := h.exterior_sum hχ hζ A d p hd hc
  obtain ⟨D,hD,hd'⟩ := hχ.outer_sum (ι := ι) V hζ h.base he
  refine ⟨K,J,D,hK,hJ,hD,?_⟩
  intro n hn y ε S M L x H hε hs hm hl hr h₁ h₂ hx hv hu hw
  obtain ⟨hi,h₃⟩ := hk n hn y ε S M hε hs hm h₁ h₂ hx hv hu
  obtain ⟨hj,h₄⟩ := hd' n x ε S L _ hε hl hr hx hw
  refine ⟨hi,hj,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ h₃)⟩
  have hp : 0 < H := pow_pos (base_pos h.base) _
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),norm_sub_rev]
  exact mul_le_mul_of_nonneg_left h₄ (by positivity)

end UniqueCFT.Rigidity.Profile
end
