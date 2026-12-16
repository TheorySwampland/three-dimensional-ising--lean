module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTracePrice
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapBudget
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitChargeCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At each occupied site, only the change of logarithmic current
on the two adjacent cuts is used. The factor containing the total
transport cost cancels in that difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p V : ℕ → E} {n : ℕ} {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ}
    {u : ℝ → ℝ} {C ε : ℝ}

def flowPrice (p : ℕ → E) (J : Fin (n+1) → E) (w α : Fin (n+1) → ℝ) :=
  ∑ i ∈ bendSites (sites Fin.val w), max 0
    ((log ‖flow Fin.val J w (i-1)‖ - log ‖flow Fin.val J w i‖) *
      residual p Fin.val J w α i)

theorem flowPrice_nonneg : 0 ≤ flowPrice p J w α :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem flow_charge (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hε : 0 ≤ ε) (hu : Blend u C ε) :
    let M := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w
    (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) ≤
      (∑ i ∈ range n, u (log (M/‖flow Fin.val J w i‖)) *
        ⟪flow Fin.val J w i,p (i+1)-p i⟫) + ε*flowPrice p J w α := by
  intro M
  let r := fun i => log M - log ‖flow Fin.val J w i‖
  have hr (q : ℕ × ℕ) (hq : q ∈ gaps (sites Fin.val w)) : r (q.2-1) = r q.1 := by
    have hq' := (mem_filter.mp hq).2.1
    unfold r
    rw [gap_flow hq (k := q.2-1) (mem_Ico.mpr (by omega))]
  have ht := trace_charge hw ha hJ hm hε hu r hr
  refine ht.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · unfold r
    rw [budget_sum hJ p (fun x => u (log M-log ‖x‖))]
    refine sum_congr rfl fun i hi => ?_
    by_cases hx : flow Fin.val J w i = 0
    · simp [hx]
    by_cases hy : p (i+1)-p i = 0
    · simp [hy]
    have hM : 0 < M := (mul_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)).trans_le
      (single_le_sum (f := fun j => ‖p (j+1)-p j‖ * ‖flow Fin.val J w j‖)
        (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi)
    rw [log_div hM.ne' (norm_ne_zero_iff.mpr hx)]
  · simp only [tracePrice,r,sub_sub_sub_cancel_left,flowPrice]

theorem flow_packet (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i)) :
    PacketBudget p J w (((size w:ℝ)+2) *
      cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w + flowPrice p J w α) := by
  intro ε C f V hε hf hv
  have hp := flow_charge hw ha hJ hm hε hf
  have ht := (abs_le.mp (budget_error hJ hf hε p)).1
  have hg := (gap_error hJ p V (fun q => f (log ‖chord p q‖)) (by positivity) hv).1
  rw [gap_sum hJ V,gap_sum hJ p]
  simp only [charge,chord] at hp ht hg
  linarith only [hp,ht,hg]

end UniqueCFT.Rigidity.Velocity.Circuit
end
