module

public import UniqueCFT.Analysis.Rigidity.Newton.CoverMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The degree can be enlarged without changing the tracks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U : ℝ} {m n : ℕ} {f : (E × ℝ) × ℝ → ℝ}

def Pattern.mono (p : Pattern f a L U m) (hm : m ≤ n) : Pattern f a L U n where
  B := p.B
  branch := p.branch
  inside := p.inside
  estimates := by
    obtain ⟨C,hC,δ,hδ,hp⟩ := p.estimates
    obtain ⟨η,hη,ε,hε,he⟩ := p.margin
    let R := max 1 (U-L)
    have hR : 1 ≤ R := le_max_left _ _
    have hC₀ := zero_le_one.trans hC
    have hC' : C ≤ C*R^(n-m) := le_mul_of_one_le_right hC₀ (one_le_pow₀ hR)
    refine ⟨_,hC.trans hC',min δ ε,lt_min hδ hε,?_⟩
    intro y hy r hr u hu
    have hδ' := min_le_left δ ε
    have hε' := min_le_right δ ε
    obtain ⟨⟨b,hb,ht⟩,hg⟩ := hp y (ball_subset_ball hδ' hy) r
      ⟨hr.1,hr.2.trans hδ'⟩ u hu
    constructor
    · refine ⟨b,hb,?_⟩
      have hi := he y (ball_subset_ball hε' hy) r ⟨hr.1,hr.2.trans hε'⟩ b hb
      have hd : |u-b (y,r)| ≤ R := by
        refine (abs_le.mpr ⟨?_,?_⟩ : |u-b (y,r)| ≤ U-L).trans (le_max_right _ _)
        · linarith only [hu.1,hi.2,hη]
        · linarith only [hu.2,hi.1,hη]
      have hh := mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hd (n-m))
        (pow_nonneg (abs_nonneg _) _) (mul_nonneg hC₀ (abs_nonneg _))
      rwa [← pow_add,Nat.add_sub_of_le hm,mul_right_comm C] at hh
    intro z hz s hs w hw K hK h
    refine (hg z (ball_subset_ball hδ' hz) s hs w hw K hK h).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hC' (pow_le_pow_right₀ hK hm)
        (pow_nonneg (zero_le_one.trans hK) _) (hC₀.trans hC')) (abs_nonneg _)

end UniqueCFT.Rigidity.Newton
end
