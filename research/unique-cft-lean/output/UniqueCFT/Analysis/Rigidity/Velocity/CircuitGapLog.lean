module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The logarithm itself needs no cutoff. The comparison between
a chord and the packet radius only uses the elementary tangent
bound for the logarithm on the positive half line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}

theorem log_gap_bound (x y : E) {M : ℝ} (h : ‖y‖ * ‖x‖ ≤ M) :
    |Real.log ‖y‖ * ⟪x,y⟫ - Real.log (M/‖x‖) * ⟪x,y⟫| ≤ M := by
  have hM := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h
  by_cases hx : x = 0
  · simpa [hx] using hM
  by_cases hy : y = 0
  · simpa [hy] using hM
  have hn := norm_pos_iff.mpr hx
  have hm := norm_pos_iff.mpr hy
  have hl := (le_div_iff₀ hn).mpr h
  rw [←sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (Real.log_le_log hm hl)),←Real.log_div (hm.trans_le hl).ne' hm.ne']
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
    (Real.log_nonneg ((one_le_div hm).mpr hl))).trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.log_le_self (by positivity))
    (mul_nonneg hn.le hm.le)).trans_eq ?_
  rw [mul_comm ‖x‖,←mul_assoc,div_mul_cancel₀ _ hm.ne',div_mul_cancel₀ _ hn.ne']

theorem gap_log_error (h : net J w = 0) (p : ℕ → E) :
    let M := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w
    |charge p J w (fun q => Real.log ‖chord p q‖) -
      ∑ i ∈ range n, Real.log (M/‖flow Fin.val J w i‖) *
        ⟪flow Fin.val J w i,p (i+1)-p i⟫| ≤ size w * M := by
  intro M
  have hM : 0 ≤ M := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [←budget_sum h p (fun x => Real.log (M/‖x‖)),charge,charge,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans (b := ∑ _ ∈ gaps (sites Fin.val w), M) ?_ ?_)
  · apply sum_le_sum
    intro q hq
    apply log_gap_bound
    refine le_trans ?_ (gap_cost h p)
    exact single_le_sum (f := fun r => ‖chord p r‖ * ‖flow Fin.val J w r.1‖)
      (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hq
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gap_size _ _)) hM

theorem gap_log_terms (h : net J w = 0) (p : ℕ → E) :
    let M := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w
    |charge p J w (fun q => Real.log ‖chord p q‖) -
      (Real.log M * (∑ i ∈ range n, ⟪flow Fin.val J w i,p (i+1)-p i⟫) -
      ∑ i ∈ range n, Real.log ‖flow Fin.val J w i‖ *
        ⟪flow Fin.val J w i,p (i+1)-p i⟫)| ≤ size w * M := by
  intro M
  have he (i : ℕ) (hi : i ∈ range n) :
      Real.log (M/‖flow Fin.val J w i‖) * ⟪flow Fin.val J w i,p (i+1)-p i⟫ =
      (Real.log M - Real.log ‖flow Fin.val J w i‖) * ⟪flow Fin.val J w i,p (i+1)-p i⟫ := by
    by_cases hx : flow Fin.val J w i = 0
    · simp [hx]
    by_cases hy : p (i+1)-p i = 0
    · simp [hy]
    have hx' := norm_pos_iff.mpr hx
    have hM : 0 < M := (mul_pos (norm_pos_iff.mpr hy) hx').trans_le
      (single_le_sum (f := fun j => ‖p (j+1)-p j‖ * ‖flow Fin.val J w j‖)
        (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi)
    rw [Real.log_div hM.ne' hx'.ne']
  have hr := gap_log_error h p
  dsimp only at hr
  rw [sum_congr rfl he] at hr
  simpa only [sub_mul,sum_sub_distrib,←mul_sum] using hr

end UniqueCFT.Rigidity.Velocity.Circuit
end
