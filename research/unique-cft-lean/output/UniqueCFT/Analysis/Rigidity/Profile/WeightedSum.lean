module

public import UniqueCFT.Analysis.Rigidity.Profile.WeightedIntegral
public import UniqueCFT.Analysis.Rigidity.Profile.WindowSum

/-! The full initial lattice data paired with two moving cutoffs
agrees with the corresponding continuous kernel integral to every
polynomial order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {χ ζ : Vector → ℝ} {r s : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ}
    {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.truncate_sum (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (A d p : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 0 < n → ∀ (y : Grid (ι × Fin 3)) (ε S : ℝ),
      let x := site b n y
      0 < ε → ε ≤ S → (b:ℝ)^n ≤ ((b:ℝ)^n * ε)^d → s*S ≤ ((b:ℝ)^n)^A →
      ‖x‖ ≤ ((b:ℝ)^n)^A → (r+1)*ε ≤ (separation ι).val x →
      ‖(((b:ℝ)^n)^3)⁻¹ • (∑' z : Grid (Fin 3),
          truncate χ ζ x ε S (site b n z) • normalized C f n (extendGrid y z)) -
        ∫ z, truncate χ ζ x ε S z • kernel b C f (extend x z)‖ ≤ K / ((b:ℝ)^n)^p := by
  obtain ⟨B,hB⟩ := hχ.windows hζ ι
  obtain ⟨K,hK,hk⟩ := h.window_sum (separation_stable _) A d p hd B
  exact ⟨K,hK,fun n hn y ε S he hs hl ht hx hv =>
    hk n hn ε _ _ _ (site_extendGrid b n y) he hl (hB _ ε S _ he hs ht hx hv)⟩

end UniqueCFT.Rigidity.Profile
end
