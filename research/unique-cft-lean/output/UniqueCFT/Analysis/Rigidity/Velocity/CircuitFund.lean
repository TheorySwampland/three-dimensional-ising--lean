module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPartition
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recursive bound for the vertical transport cost. The chosen
split reduces the number of occupied atoms on both sides, and the
original cost also pays the net charges over the parent interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n a b N : ℕ} {d : ℕ → ℝ} {z : ι → ℕ} {w : ι → ℝ}

theorem fund_split (hd : ∀ k < n, 0 ≤ d k) (hw : ∀ i, 0 ≤ w i)
    (hsize : size w ≤ N+1) (hs : Span z w a b) (hab : a < b) (hb : b ≤ n) (v : ι → E) :
    ∃ (u t : ι → ℝ) (l r : ℕ), w = u+t ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ t i) ∧
      size u ≤ N ∧ size t ≤ N ∧ Span z u a l ∧ Span z t r b ∧
      a ≤ l ∧ l < r ∧ r ≤ b ∧
      fund d n z v u a l + fund d n z v t r b +
        span d a b * (‖net v u‖ + ‖net v t‖) ≤ 10*((N:ℝ)+1)*fund d n z v w a b := by
  obtain ⟨l,r,hl,hr,ha,hlr,hrb,hgap,hfee⟩ := hs.gap hd hsize hab hb
  obtain ⟨u,t,he,hu,ht,h₁,h₂,h₃,h₄⟩ := hs.partition hw hsize hl hr ha hlr hrb hgap
  refine ⟨u,t,l,r,he,hu,ht,h₁,h₂,h₃,h₄,ha,hlr,hrb,?_⟩
  obtain ⟨h₅,h₆,h₇⟩ := move_cut hd hs h₃ h₄ he hlr hb v
  have h₈ : span d a b * ‖net v u‖ ≤ ((N:ℝ)+1)*move d n z v w b := by
    refine (mul_le_mul_of_nonneg_right hfee (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hv : net v t = net v w - net v u := by
    rw [he,net_add,add_sub_cancel_left]
  have h₉ := mul_le_mul_of_nonneg_left ((congrArg norm hv).le.trans (norm_sub_le _ _))
    (span_nonneg hd hb a)
  have h₁₀ := mul_le_mul_of_nonneg_right
    (span_mono hd hb (le_refl a) (show l ≤ b by omega)) (norm_nonneg (net v u))
  have h₁₁ := mul_le_mul_of_nonneg_right
    (span_mono hd hb (show a ≤ r by omega) (le_refl b)) (norm_nonneg (net v t))
  have hp : 0 ≤ move d n z v w b :=
    sum_nonneg fun k hk => mul_nonneg (hd k (mem_range.mp hk)) (norm_nonneg _)
  have hq := mul_nonneg (span_nonneg hd hb a) (norm_nonneg (net v w))
  unfold fund
  linarith only [h₅,h₆,h₈,h₉,h₁₀,h₁₁,hp,hq,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hq]

end UniqueCFT.Rigidity.Velocity.Circuit
end
