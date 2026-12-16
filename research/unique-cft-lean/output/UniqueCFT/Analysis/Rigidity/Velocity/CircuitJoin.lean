module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Join the left and right intervals. Harder slope constraints on
the children leave enough margin to absorb an unassigned packet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}

variable {d : ℕ → ℝ} {n a b : ℕ} {z : ι → ℕ} {v : ι → E}
    {w r : ι → ℝ} {D : ℝ}

theorem Ready.join {l q : ℕ} {w' : ι → ℝ} {D' : ℝ}
    (H : Ready P L (16*K) d n z v w a l D)
    (H' : Ready P L (16*K) d n z v w' q b D')
    (h : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) (hK : 1 ≤ K)
    (hd : ∀ k, 0 ≤ d k) (ha : a ≤ l) (hl : l ≤ q) (hq : q ≤ b) (hb : b ≤ n) :
    Ready P L K d n z v (w+w') a b
      (D+D'+50*K*(span d a b*(‖net (P ∘ v) w‖+‖net (P ∘ v) w'‖))) := by
  obtain ⟨r,hr,h₁,h₂⟩ := H
  obtain ⟨r',hr',h₁',_⟩ := H'
  have hp := zero_lt_one.trans_le hK
  have hs := span_nonneg (fun k _ => hd k) hb a
  apply ((hr.join hr' hd ha hl hq hb).charge h hK hd
    (ha.trans (hl.trans hq)) hb).mono
  rw [net_add,map_add,net_map,net_map,add_assoc,add_le_add_iff_left,← mul_add,
    mul_left_comm (50*K)]
  refine mul_le_mul_of_nonneg_left ?_ hs
  have ha' := (norm_add_le (P (net v r)) (P (net v r'))).trans (add_le_add h₁ h₁')
  have hx := mul_le_mul_of_nonneg_right hK (norm_nonneg (P (net v w)))
  have hy := mul_nonneg hp.le (norm_nonneg (P (net v w')))
  linarith only [h₂,mul_le_mul_of_nonneg_left ha' hp.le,hx,hy]

theorem ready_single (h : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) (hK : 1 ≤ K)
    (hd : ∀ k, 0 ≤ d k) (hs : Span z w a a) (hw : ∀ i, 0 ≤ w i)
    (ha : a ≤ n) (v : ι → E) {C : ℝ} (hc : 0 ≤ C) :
    Ready P L K d n z v w a a (C*fund d n z (P ∘ v) w a a) := by
  have hi (i) (he : w i ≠ 0) : z i = a := le_antisymm (hs.cover i he).2 (hs.cover i he).1
  apply ((Packed.empty (a := a) (b := a) hw).charge h hK hd le_rfl ha).mono
  rw [move_single hi,span,Ico_self,sum_empty,zero_mul,zero_add]
  exact mul_nonneg hc (fund_nonneg (fun i _ => hd i) ha _ _ _ _)

end UniqueCFT.Rigidity.Velocity.Circuit
end
