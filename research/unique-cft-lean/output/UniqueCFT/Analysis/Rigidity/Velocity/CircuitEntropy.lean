module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a fixed edge, replacing individual current magnitudes by
their sum incurs a Shannon entropy cost. Vanishing packets and the
empty family are allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] {u : ℝ → ℝ} {C ε : ℝ}

private theorem entropy_term {m D x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hd : x ≤ D) :
    x * |Real.log x - Real.log D| ≤ (Real.log m * x + D/m) - x := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_mul,mul_zero,zero_add,sub_zero]
    exact div_nonneg (hx.trans hd) hm.le
  have hp := h.trans_le hd
  have ht := Real.log_le_sub_one_of_pos (div_pos (div_pos hp hm) h)
  rw [Real.log_div (div_pos hp hm).ne' h.ne',Real.log_div hp.ne' hm.ne'] at ht
  have hu := mul_le_mul_of_nonneg_right ht hx
  rw [sub_mul (D/m/x),div_mul_cancel₀ _ h.ne',one_mul] at hu
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h hd))]
  linarith only [hu]

theorem entropy_bound (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    let D := ∑ i, f i
    ∑ i, f i * |Real.log (f i) - Real.log D| ≤ Real.log (Fintype.card ι)*D := by
  intro D
  rcases isEmpty_or_nonempty ι with h|h
  · simp [D]
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by unfold m; positivity
  refine le_trans (b := ∑ i, (Real.log m * f i + D/m - f i)) ?_ ?_
  · exact sum_le_sum fun i _ => entropy_term hm (hf i)
      (single_le_sum (f := f) (fun j _ => hf j) (mem_univ i))
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  change Real.log m * D + m*(D/m) - D ≤ Real.log m * D
  rw [mul_div_cancel₀ _ hm.ne',add_sub_cancel_right]

variable [NormedAddCommGroup E]

theorem norm_entropy (q : ι → E) :
    let D := ∑ i, ‖q i‖
    ∑ i, ‖q i‖ * |Real.log ‖q i‖ - Real.log D| ≤ Real.log (Fintype.card ι)*D :=
  entropy_bound _ (fun _ => norm_nonneg _)

theorem rate_entropy_term (hU : Blend u C ε) {M x D : ℝ}
    (hM : 0 ≤ M) (hx : 0 ≤ x) (hd : x ≤ D) (he : 0 ≤ ε) :
    |u (Real.log (M/x)) - u (Real.log (M/D))| * x ≤
      ε * (x * |Real.log x - Real.log D|) := by
  rcases hx.eq_or_lt with hx|hx
  · simp [←hx]
  rcases hM.eq_or_lt with hM|hM
  · simp only [←hM,zero_div,sub_self,abs_zero,zero_mul]
    positivity
  have hD := hx.trans_le hd
  rw [Real.log_div hM.ne' hD.ne',Real.log_div hM.ne' hx.ne']
  have h₁ := Real.log_le_log hx hd
  have h₂ := sub_le_sub_left h₁ (Real.log M)
  rw [abs_of_nonpos (sub_nonpos.mpr (hU.anti h₂)),neg_sub,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr h₁)]
  refine (mul_le_mul_of_nonneg_right (hU.drop _ _ h₂) hx.le).trans_eq ?_
  ring

theorem rate_entropy (hU : Blend u C ε) (he : 0 ≤ ε) (M : ι → ℝ)
    (hM : ∀ i, 0 ≤ M i) (q : ι → E) :
    let D := ∑ i, ‖q i‖
    ∑ i, |u (Real.log (M i/‖q i‖))-u (Real.log (M i/D))| * ‖q i‖ ≤
      ε * (∑ i, ‖q i‖ * |Real.log ‖q i‖ - Real.log D|) := by
  intro D
  rw [mul_sum]
  exact sum_le_sum fun i _ => rate_entropy_term hU (hM i) (norm_nonneg _)
    (single_le_sum (f := fun i => ‖q i‖) (fun j _ => norm_nonneg _) (mem_univ i)) he

theorem flow_entropy [NormedSpace ℝ E] (hU : Blend u C ε) (he : 0 ≤ ε) (M : ι → ℝ)
    (hM : ∀ i, 0 ≤ M i) (q : ι → E) :
    let D := ∑ i, ‖q i‖
    ‖(∑ i, u (Real.log (M i/‖q i‖)) • q i) -
      ∑ i, u (Real.log (M i/D)) • q i‖ ≤ ε * (Real.log (Fintype.card ι)*D) := by
  intro D
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    (le_trans ?_ ((rate_entropy hU he M hM q).trans
      (mul_le_mul_of_nonneg_left (norm_entropy q) he)))
  exact sum_le_sum fun i _ => by rw [←sub_smul,norm_smul,Real.norm_eq_abs]

end UniqueCFT.Rigidity.Velocity.Circuit
end
