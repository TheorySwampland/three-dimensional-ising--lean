module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapTime
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! A packet has at most one active interval per occupied atom.
The elapsed length of a gap may be replaced by the full packet
cost divided by its own current. This makes the resulting rate a
function of the current at a single edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    {u : ℝ → ℝ} {C ε : ℝ}

private theorem gap_budget_aux (h : net J w = 0) (hU : Blend u C ε) (he : 0 ≤ ε)
    (p : ℕ → E) (s : ℕ × ℕ → ℝ)
    (hs : ∀ q ∈ gaps (sites Fin.val w), ‖chord p q‖ ≤ s q ∧ s q ≤ duration p q) :
    let M := cost (fun k => ‖p (k+1)-p k‖) n Fin.val J w
    |charge p J w (fun q => u (Real.log (s q))) -
      charge p J w (fun q => u (Real.log (M/‖flow Fin.val J w q.1‖)))| ≤
        ε * size w * M := by
  intro M
  have hM : 0 ≤ M := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb (q) (hq : q ∈ gaps (sites Fin.val w)) :
      duration p q * ‖flow Fin.val J w q.1‖ ≤ M := by
    unfold M
    rw [← duration_cost h p]
    exact single_le_sum (f := fun r => duration p r * ‖flow Fin.val J w r.1‖)
      (fun r _ => mul_nonneg (duration_nonneg _ r) (norm_nonneg _)) hq
  rw [charge,charge,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans (b := ∑ _ ∈ gaps (sites Fin.val w), ε*M) ?_ ?_)
  · refine sum_le_sum fun q hq => ?_
    have ht := hs q hq
    let x := flow Fin.val J w q.1
    change |u (Real.log (s q))*⟪x,chord p q⟫ -
      u (Real.log (M/‖x‖))*⟪x,chord p q⟫| ≤ ε*M
    by_cases hx : x = 0
    · simp only [hx,inner_zero_left,mul_zero,sub_self,abs_zero]
      exact mul_nonneg he hM
    have hp := norm_pos_iff.mpr hx
    have hr := (norm_nonneg _).trans ht.1
    have hl : s q ≤ M/‖x‖ := ht.2.trans ((le_div_iff₀ hp).mpr (hb q hq))
    have hu := hU.log_drop he hr hl
    rw [←sub_mul,abs_mul]
    have hv : |⟪x,chord p q⟫| ≤ s q * ‖x‖ :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht.1 hp.le)
    refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (hu.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hr) he)) hp.le).trans_eq ?_
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [sum_const,nsmul_eq_mul,←mul_assoc,mul_comm _ ε]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (gap_size _ _)) he) hM

theorem gap_budget (h : net J w = 0) (hU : Blend u C ε) (he : 0 ≤ ε) (p : ℕ → E) :
    let M := cost (fun k => ‖p (k+1)-p k‖) n Fin.val J w
    |charge p J w (fun q => u (Real.log (duration p q))) -
      charge p J w (fun q => u (Real.log (M/‖flow Fin.val J w q.1‖)))| ≤
        ε * size w * M :=
  gap_budget_aux h hU he p (duration p) fun _ hq =>
    ⟨duration_chord p (mem_filter.mp hq).2.1.le,le_rfl⟩

theorem budget_sum (h : net J w = 0) (p : ℕ → E) (k : E → ℝ) :
    charge p J w (fun q => k (flow Fin.val J w q.1)) =
    ∑ i ∈ range n, k (flow Fin.val J w i) * ⟪flow Fin.val J w i,p (i+1)-p i⟫ := by
  rw [←gap_telescope (fun i => Nat.le_of_lt_succ i.isLt) h
    (fun i x => k x * ⟪x,p (i+1)-p i⟫) (by simp)]
  refine sum_congr rfl fun q hq => ?_
  have hq' := (mem_filter.mp hq).2.1.le
  have ht : ∑ i ∈ Ico q.1 q.2, (p (i+1)-p i) = chord p q := by
    rw [sum_Ico_eq_sub _ hq',sum_range_sub p,sum_range_sub p,chord]
    abel
  rw [←ht,inner_sum,mul_sum]

theorem budget_error (h : net J w = 0) (hU : Blend u C ε) (he : 0 ≤ ε) (p : ℕ → E) :
    let M := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w
    |charge p J w (fun q => u (Real.log ‖chord p q‖)) -
      ∑ i ∈ range n, u (Real.log (M/‖flow Fin.val J w i‖)) *
        ⟪flow Fin.val J w i,p (i+1)-p i⟫| ≤ ε * size w * M := by
  intro M
  rw [←budget_sum h p (fun x => u (Real.log (M/‖x‖)))]
  exact gap_budget_aux h hU he p (fun q => ‖chord p q‖)
    fun _ hq => ⟨le_rfl,duration_chord p (mem_filter.mp hq).2.1.le⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
