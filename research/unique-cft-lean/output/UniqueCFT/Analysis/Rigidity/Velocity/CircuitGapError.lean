module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapCost
public import UniqueCFT.Analysis.Rigidity.Velocity.AngularFamily
import Mathlib.Tactic.Linarith

/-! The signed work error of a velocity on the occupied chords is
paid by the path transport cost. The same cost bounds the absolute
work of the original chords. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {ε : ℝ}

theorem gap_error (h : net J w = 0) (p V : ℕ → E) (k : ℕ × ℕ → ℝ)
    (hε : 0 ≤ ε) (he : ∀ q ∈ gaps (sites Fin.val w),
      ‖chord V q - k q • chord p q‖ ≤ ε*‖chord p q‖) :
    let G := gaps (sites Fin.val w)
    let A := fun q : ℕ × ℕ => ⟪flow Fin.val J w q.1,chord p q⟫
    let B := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w
    (∑ q ∈ G, k q * A q) ≤ (∑ q ∈ G, ⟪flow Fin.val J w q.1,chord V q⟫) + ε*B ∧
      (∑ q ∈ G, |A q|) ≤ B := by
  intro G A B
  have hb : ∑ q ∈ G, ‖chord p q‖ * ‖flow Fin.val J w q.1‖ ≤ B := gap_cost h p
  constructor
  · refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hε))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hd := (abs_real_inner_le_norm (flow Fin.val J w q.1) _).trans
      (mul_le_mul_of_nonneg_left (he q hq) (norm_nonneg _))
    rw [inner_sub_right,real_inner_smul_right,mul_comm ‖flow Fin.val J w q.1‖,mul_assoc] at hd
    unfold A
    linarith only [(abs_le.mp hd).1]
  refine (sum_le_sum fun q _ => ?_).trans hb
  rw [mul_comm]
  exact abs_real_inner_le_norm _ _

end UniqueCFT.Rigidity.Velocity.Circuit
end
