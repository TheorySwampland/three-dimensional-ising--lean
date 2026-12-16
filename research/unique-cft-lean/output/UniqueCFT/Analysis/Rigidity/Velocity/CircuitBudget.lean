module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasic
import Mathlib.Tactic.Linarith

/-! The flow is constant on the empty gap. It pays for moving
the entire net left charge across that gap. The right charge
only sees the additional cost of subtracting this constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n a b l r : ℕ} {d : ℕ → ℝ} {z : ι → ℕ} {w u t : ι → ℝ}

theorem Span.integral (h : Span z w a b) (hn : b ≤ n) (d : ℕ → ℝ) (v : ι → E) :
    move d n z v w b = ∑ k ∈ Ico a b, d k * ‖flow z v w k‖ := by
  have hs : Ico a b ⊆ range n :=
    fun _ hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hn)
  rw [move,←sum_subset hs]
  · exact sum_congr rfl fun k hk => by
      rw [ite_eq_right (not_le.mpr (mem_Ico.mp hk).2),sub_zero]
  intro k _ hk
  by_cases hi : b ≤ k
  · rw [ite_eq_left hi,flow_after h hi,sub_self,norm_zero,mul_zero]
  rw [mem_Ico] at hk
  rw [ite_eq_right hi,flow_before h (by omega : k < a),sub_zero,norm_zero,mul_zero]

theorem move_cut (hd : ∀ k < n, 0 ≤ d k) (h : Span z w a b)
    (hl : Span z u a l) (hr : Span z t r b) (he : w = u+t)
    (hlr : l < r) (hn : b ≤ n) (v : ι → E) :
    move d n z v u l ≤ move d n z v w b ∧
      move d n z v t b ≤ move d n z v w b + span d a b * ‖net v u‖ ∧
      span d l r * ‖net v u‖ ≤ move d n z v w b := by
  have ha := hl.le
  have hb := hr.le
  have sub (s e : ℕ) (hs : a ≤ s) (hk : e ≤ b) :
      (∑ k ∈ Ico s e, d k * ‖flow z v w k‖) ≤
      ∑ k ∈ Ico a b, d k * ‖flow z v w k‖ :=
    sum_le_sum_of_subset_of_nonneg (fun _ hj =>
      mem_Ico.mpr ⟨hs.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans_le hk⟩)
      (fun k hj _ => mul_nonneg (hd k ((mem_Ico.mp hj).2.trans_le hn)) (norm_nonneg _))
  rw [hl.integral (by omega : l ≤ n),h.integral hn,hr.integral hn]
  refine ⟨le_trans ?_ (sub a l le_rfl (by omega)),?_,le_trans ?_ (sub l r ha hb)⟩
  · refine sum_le_sum fun k hk => ?_
    have h₀ := (mem_Ico.mp hk).2.trans hlr
    rw [he,flow_add,flow_before hr h₀,add_zero]
  · refine le_trans ?_ (add_le_add (sub r b (by omega) le_rfl)
      (mul_le_mul_of_nonneg_right (span_mono hd hn (by omega : a ≤ r) le_rfl) (norm_nonneg _)))
    rw [span,sum_mul,←sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_Ico.mp hk
    have hv : flow z v t k = flow z v w k - net v u := by
      rw [he,flow_add,flow_after hl (by omega : l ≤ k),add_sub_cancel_left]
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left ((congrArg norm hv).le.trans (norm_sub_le _ _))
      (hd _ (hk'.2.trans_le hn))
  rw [span,sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [he,flow_add,flow_before hr (mem_Ico.mp hk).2,flow_after hl (mem_Ico.mp hk).1,add_zero]

end UniqueCFT.Rigidity.Velocity.Circuit
end
