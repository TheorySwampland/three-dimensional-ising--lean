module

public import UniqueCFT.Analysis.Rigidity.Passage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-sided comparison of residuals transfers the same paths
and the same length exponent, with a different multiplicative bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
    {v w : E → ℝ} {S : Set E} {K D α : ℝ}

theorem Passage.compare (h : Passage S v D α) (hD : 0 < D) (hα : 0 < α)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) (hK : 0 < K)
    (h₁ : ∀ x, w x ≤ K*v x) (h₂ : ∀ x, v x ≤ K*w x) :
    Passage S w (max (K*D*K) (D*K^α)) α := by
  filter_upwards [h] with x hx
  obtain ⟨p,hp,hz,hm,hl⟩ := hx
  refine ⟨p,hp,?_,?_,?_⟩
  · have he := h₁ (p 1)
    rw [hz,mul_zero] at he
    exact he.antisymm (hw _)
  · intro t ht
    refine ⟨(hm t ht).1,(h₁ _).trans ?_⟩
    calc
      K * v (p t) ≤ K * (D*v x) := mul_le_mul_of_nonneg_left (hm t ht).2 hK.le
      _ ≤ K * (D*(K*w x)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h₂ x) hD.le) hK.le
      _ = K * D * K * w x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _)
  intro t ht u hu
  refine (hl t ht u hu).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv x) (h₂ x) hα.le) hD.le
  rw [Real.mul_rpow hK.le (hw x),← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hw _) _))

end UniqueCFT.Rigidity
end
