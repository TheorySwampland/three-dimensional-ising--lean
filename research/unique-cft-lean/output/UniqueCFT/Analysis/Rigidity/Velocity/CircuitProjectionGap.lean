module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionClip
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Switch from chord length to a clipped flow density. The
debit is bounded by the packet mass once per occupied gap.
This avoids paying for the full length of a winding path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Real Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R M : ℝ} {d x : E}

theorem clip_gap (hr : 0 < R) (hd : ‖d‖ ≤ R) (hb : ‖d‖ * ‖x‖ ≤ M) :
    max (log (R * ‖x‖ / M)) 0 * ⟪x,d⟫ - M ≤ log (R / ‖d‖) * ⟪x,d⟫ := by
  have hm := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hb
  by_cases h : ‖d‖ * ‖x‖ = 0
  · have hz := abs_nonpos_iff.mp (by rw [←h,mul_comm]; exact abs_real_inner_le_norm x d :
      |⟪x,d⟫| ≤ 0)
    rw [hz,mul_zero,mul_zero]
    exact sub_nonpos.mpr hm
  have hp : 0 < ‖d‖ * ‖x‖ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).lt_of_ne (Ne.symm h)
  have hd' := (norm_nonneg _).lt_of_ne (left_ne_zero_of_mul h).symm
  have hx := (norm_nonneg _).lt_of_ne (right_ne_zero_of_mul h).symm
  have hM := hp.trans_le hb
  let u := log (R/‖d‖)
  let v := log (R*‖x‖/M)
  have hu : 0 ≤ u := log_nonneg ((one_le_div hd').mpr hd)
  have hv : u-v = log (M/(‖d‖*‖x‖)) := by
    unfold u v
    rw [←log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have ht : v ≤ u := sub_nonneg.mp (by rw [hv]; exact log_nonneg ((one_le_div hp).mpr hb))
  have he : u-max v 0 ≤ M/(‖d‖ * ‖x‖) := calc
    _ ≤ u-v := sub_le_sub_left (le_max_left _ _) _
    _ = _ := hv
    _ ≤ _ := log_le_self (by positivity)
  have hl : -⟪x,d⟫ ≤ ‖d‖ * ‖x‖ := by
    rw [mul_comm]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hz := (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (max_le ht hu))).trans
    ((le_div_iff₀ hp).mp he)
  change max v 0 * _ - M ≤ u * _
  linarith only [hz]

variable {n N : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}

theorem clip_packet (h : net J w = 0) (hs : size w ≤ N)
    (hr : 0 < R) (hp : ∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ R) :
    let M := cost (fun k => ‖p (k+1)-p k‖) n Fin.val J w
    (∑ i ∈ range n, ⟪flow Fin.val J w i,p (i+1)-p i⟫ *
      max (log (R * ‖flow Fin.val J w i‖ / M)) 0) - N*M ≤
      charge p J w (fun q => log (R / ‖chord p q‖)) := by
  intro M
  let k (x : E) := max (log (R * ‖x‖ / M)) 0
  have he : (∑ i ∈ range n, ⟪flow Fin.val J w i,p (i+1)-p i⟫ *
      k (flow Fin.val J w i)) = charge p J w (fun q => k (flow Fin.val J w q.1)) := by
    rw [budget_sum h p k]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  change (∑ i ∈ range n, ⟪flow Fin.val J w i,p (i+1)-p i⟫ *
      k (flow Fin.val J w i)) - N*M ≤ _
  rw [he]
  let S := gaps (sites Fin.val w)
  have hM : 0 ≤ M := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hn (i) (hi : i ∈ sites Fin.val w) : i ≤ n := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact Nat.le_of_lt_succ j.isLt
  have hcard : (∑ _ ∈ S, M) ≤ N*M := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((gap_size _ _).trans hs)) hM
  refine (sub_le_sub le_rfl hcard).trans ?_
  unfold charge
  rw [←sum_sub_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hq).1
  have h₃ := (mem_filter.mp hq).2.1
  apply clip_gap hr (hp _ (hn _ h₁) _ (hn _ h₂))
  refine (mul_le_mul_of_nonneg_right (duration_chord p h₃.le) (norm_nonneg _)).trans ?_
  unfold M
  rw [←duration_cost h p]
  exact single_le_sum (f := fun q => duration p q * ‖flow Fin.val J w q.1‖)
    (fun _ _ => mul_nonneg (duration_nonneg _ _) (norm_nonneg _)) hq

end UniqueCFT.Rigidity.Velocity.Circuit
end
