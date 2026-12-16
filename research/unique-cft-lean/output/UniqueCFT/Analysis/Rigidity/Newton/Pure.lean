module

public import UniqueCFT.Analysis.Rigidity.Newton.Pattern
public import UniqueCFT.Analysis.Rigidity.Newton.OuterMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With no lower terms, the origin is the only track needed.
The analytic unit is bounded on a single common box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter Hadamard
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

theorem Data.pure (d : Data f a m) (hi : d.indices = ∅) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ P : Pattern f a (-ρ) ρ (m+1), ∀ b ∈ P.B, b (a,0) = 0 := by
  obtain ⟨R,hR,h⟩ := Data.Scale.outer_data d
  let L := |coeff f (m+1) (a,0)|
  let C := max 1 ((L+1)/(L/2))
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hL : 0 < L := abs_pos.mpr d.centered.leading
  have hC : 1 ≤ C := le_max_left _ _
  have hc : L+1 ≤ C*(L/2) := (div_le_iff₀ (half_pos hL)).mp (le_max_right _ _)
  have he (y) (hy : y ∈ ball a ρ) (r) (hr : r ∈ Ioc (0:ℝ) ρ) (u) (hu : u ∈ Icc (-ρ) ρ) :
      |f ((y,r),u)| ≤ (L+1)*|u|^(m+1) ∧ (L+1)*|u|^(m+1) ≤ C*|f ((y,r),u)| := by
    have ht : ((y,r),u) ∈ ball ((a,(0:ℝ)),(0:ℝ)) R := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff,
        Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos hr.1]
      exact ⟨⟨(mem_ball.mp hy).trans (half_lt_self hR),hr.2.trans_lt (half_lt_self hR)⟩,
        (abs_le.mpr hu).trans_lt (half_lt_self hR)⟩
    obtain ⟨he,hl,hh,_⟩ := h _ ht
    rw [hi,Finset.sum_empty,zero_add] at he
    rw [he,abs_mul,abs_pow,mul_comm (|u|^(m+1))]
    refine ⟨mul_le_mul_of_nonneg_right hh (pow_nonneg (abs_nonneg u) _),?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hC))) (pow_nonneg (abs_nonneg u) _)
  let b : Track E := fun _ => 0
  refine ⟨ρ,hρ,⟨{b},?_,?_,C,hC,ρ,hρ,?_⟩,?_⟩
  · intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨1,one_pos,analyticAt_const⟩
  · intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨neg_lt_zero.mpr hρ,hρ⟩
  · intro y hy r hr u hu
    have hh := (he y hy r hr u hu).2
    refine ⟨⟨b,Finset.mem_singleton_self _,?_⟩,?_⟩
    · rw [show b (y,r) = 0 from rfl,sub_zero]
      exact (le_mul_of_one_le_left (pow_nonneg (abs_nonneg u) _)
        (le_add_of_nonneg_left hL.le)).trans hh
    intro z hz s hs w hw K hk ht
    have ht' : |w| ≤ K*|u| := by
      simpa only [b,sub_zero] using ht b (Finset.mem_singleton_self b)
    refine (he z hz s ⟨hs.1,hs.2.trans hr.2⟩ w hw).1.trans ?_
    calc
      _ ≤ (L+1)*(K*|u|)^(m+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) ht' _) (by positivity)
      _ = K^(m+1)*((L+1)*|u|^(m+1)) := by rw [mul_pow,mul_left_comm]
      _ ≤ K^(m+1)*(C*|f ((y,r),u)|) :=
        mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hk) _)
      _ = _ := by ring
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  rfl

end UniqueCFT.Rigidity.Newton
end
