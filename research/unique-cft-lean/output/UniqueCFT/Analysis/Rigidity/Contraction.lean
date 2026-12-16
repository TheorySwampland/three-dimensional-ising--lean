module

public import UniqueCFT.Analysis.Scaling.Split
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite sum of iterate norms gives one-step contraction on the
stable and reversed unstable components, without changing the Banach
space used for the derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E}

structure Gauge (S : Split A) where
  size : E → ℝ
  C : ℝ
  gap : ℝ
  lower : ∀ x, ‖x‖ ≤ size x
  upper : ∀ x, size x ≤ C * ‖x‖
  triangle : ∀ x y, size (x+y) ≤ size x + size y
  regular : Continuous size
  control : 1 ≤ C
  pos : 0 < gap
  small : gap ≤ 1
  stable : ∀ x, size (A (S.stable x)) ≤ (1-gap) * size (S.stable x)
  unstable : ∀ x, size (S.unstable x) ≤ (1-gap) * size (A (S.unstable x))

namespace Gauge

variable (A)
def window (n : ℕ) (x : E) := ∑ k ∈ Finset.range n, ‖(A^k) x‖

theorem window_diff (n : ℕ) (x : E) :
    window A n (A x) - window A n x = ‖(A^n) x‖ - ‖x‖ := by
  rw [window,window,← Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun k : ℕ => ‖(A^k) x‖) n
  simpa only [pow_succ,mul_apply_eq_comp,pow_zero,one_apply_eq_self] using h

variable {A}

theorem exists_gauge (S : Split A) : Nonempty (Gauge S) := by
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and S.contraction).exists
  let C := 1 + ∑ k ∈ Finset.range n, ‖A^k‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hc := zero_lt_one.trans_le hC
  let δ := (1:ℝ) / (2*C)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := by
    unfold δ
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hC])
  have hu (x : E) : window A n x ≤ C * ‖x‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg x))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => (A^k).le_opNorm x
  have hh (x : E) : δ * window A n x ≤ ‖x‖/2 := by
    apply (mul_le_mul_of_nonneg_left (hu x) hd.le).trans_eq
    unfold δ
    rw [← mul_assoc,one_div,inv_mul_eq_div]
    field_simp
  refine ⟨⟨window A n,C,δ,?_,hu,?_,?_,hC,hd,hd'.trans (by norm_num),?_,?_⟩⟩
  · intro x
    have he := Finset.single_le_sum (f := fun k => ‖(A^k) x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr hn)
    simpa only [window,pow_zero,one_apply_eq_self] using he
  · intro x y
    simp only [window,map_add,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => norm_add_le _ _
  · exact continuous_finsetSum _ fun k _ => (A^k).continuous.norm
  · intro x
    linarith only [window_diff A n (S.stable x),hh (S.stable x),(h x).1]
  · intro x
    have he : 0 ≤ window A n (A (S.unstable x)) - window A n (S.unstable x) - ‖S.unstable x‖ :=
      by linarith only [window_diff A n (S.unstable x),(h x).2]
    have hs := mul_le_mul_of_nonneg_right hd'
      (show 0 ≤ window A n (A (S.unstable x)) - window A n (S.unstable x) by
        linarith only [he,norm_nonneg (S.unstable x)])
    linarith only [he,hs,hh (S.unstable x)]

end Gauge
end UniqueCFT.Rigidity
end
