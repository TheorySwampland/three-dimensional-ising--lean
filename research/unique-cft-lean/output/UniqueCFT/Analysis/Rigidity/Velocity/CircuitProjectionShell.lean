module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionPrice
public import UniqueCFT.Analysis.Rigidity.Velocity.ShellBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Signed logarithmic arc work in a sparse resolution is bounded
by its transport cost, a diameter term and the concentration of
the negative projections at the cuts of the original path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Real Finset Circuit
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m N : ℕ} {p : ℕ → E} {l : ℕ → ℝ} {K R : ℝ}
    {u : Fin m → Fin (n+1) → ℝ}

private theorem charge_ratio {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    (h : net J w = 0) (hr : 0 < R) (p : ℕ → E) :
    charge p J w (fun q => log (R/‖chord p q‖)) =
      -log R * (∑ i, ⟪w i • J i,p i⟫) - charge p J w (fun q => log ‖chord p q‖) := by
  rw [gap_sum h p,neg_mul_neg,mul_sum,charge,charge,←sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  change _ = log R * ⟪_,chord p q⟫ - _
  by_cases hd : chord p q = 0
  · simp [hd]
  rw [log_div hr.ne' (norm_ne_zero_iff.mpr hd),sub_mul]

variable [FiniteDimensional ℝ E]

theorem Resolution.chord_le (h : Resolution p l N K u)
    (hl : ∀ i, 0 ≤ l i) (hn : l n = 0)
    (hr : 0 < R) (hp : ∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ R) :
    (∑ j, charge p (jumps p l n) (u j) (fun q => log ‖chord p q‖)) ≤
      log R * energy p l n + (N+2:ℝ)*(∑ j, projectionMass p (jumps p l n) u j) +
        packetLoss p (jumps p l n) u := by
  let F : E → ℝ := 0
  have hm := h.net
  rw [←current_eq F p l 0 0 n] at hm
  have hs := current_projection_price F 0 0 hr hp hl h.full hm h.size
  have ht := full_price (F := F) (p := p) (a := 0) (b := 0) hn h.full
  dsimp only at hs ht
  rw [current_eq] at hs
  simp only [show ∀ i : Fin (n+1), current F p l 0 0 i = jumps p l n i from
    fun i => congrFun (current_eq F p l 0 0 n) i] at ht
  rw [sum_congr rfl (fun j _ => charge_ratio (h.net j) hr p),
    sum_sub_distrib,←mul_sum,ht] at hs
  unfold energy
  linarith only [hs]

theorem Resolution.log_le (h : Resolution p l N K u)
    (hl : ∀ i, 0 ≤ l i) (hn : l n = 0)
    (hr : 0 < R) (hp : ∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ R) :
    (∑ j, charge p (jumps p l n) (u j) (fun q => log (duration p q))) ≤
      log R * energy p l n + (N+3:ℝ)*(∑ j, projectionMass p (jumps p l n) u j) +
        packetLoss p (jumps p l n) u := by
  have hh := sum_le_sum (s := univ) fun j _ => (abs_le.mp (arc_gap_cost (h.net j) p)).1
  rw [sum_sub_distrib,sum_neg_distrib] at hh
  have ht := h.chord_le hl hn hr hp
  unfold projectionMass at ht ⊢
  linarith only [hh,ht]

end UniqueCFT.Rigidity.Velocity.Shell
end
