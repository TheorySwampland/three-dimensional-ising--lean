module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Evaluate each small family on its own admissible velocities.
Agreement with a scalar rate up to a transverse error suffices to
replace that real work by the directional parcel amounts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {ε : ℝ}
    [Fintype ι]

private theorem parcel_error (B : OrthonormalBasis ι ℝ E) (p : ℕ → E)
    (k : ℝ → ℝ) (U : Fin (n+1) → E)
    (hU : ∀ i j, w i ≠ 0 → w j ≠ 0 →
      ‖(U j-U i)-k ‖p j-p i‖ • (p j-p i)‖ ≤ ε*‖p j-p i‖)
    (r : ι) (i j : Fin (n+1)) :
    |parcel J w (B r) i j * k ‖p j-p i‖ * ⟪B r,p j-p i⟫ +
      parcel J w (B r) i j * ⟪B r,U i-U j⟫| ≤
      ε*(parcel J w (B r) i j * ‖p i-p j‖) := by
  rcases (parcel_nonneg J w (B r) i j).eq_or_lt with he|he
  · simp [←he]
  obtain ⟨hi,hj⟩ := parcel_active he
  have hb := (abs_real_inner_le_norm (B r) _).trans
    (mul_le_mul_of_nonneg_left (hU i j hi hj) (norm_nonneg _))
  rw [B.orthonormal.1 r,one_mul] at hb
  rw [mul_assoc,←mul_add,←real_inner_smul_right,←inner_add_right,
    show k ‖p j-p i‖ • (p j-p i) + (U i-U j) =
      -((U j-U i)-k ‖p j-p i‖ • (p j-p i)) by abel,
    inner_neg_right,abs_mul,abs_of_pos he,abs_neg,norm_sub_rev (p i),mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left hb he.le

theorem amount_estimate (B : OrthonormalBasis ι ℝ E) (p : ℕ → E)
    (hJ : net J w = 0) (hε : 0 ≤ ε) (k : ℝ → ℝ) (U : Fin (n+1) → E)
    (hU : ∀ i j, w i ≠ 0 → w j ≠ 0 →
      ‖(U j-U i)-k ‖p j-p i‖ • (p j-p i)‖ ≤ ε*‖p j-p i‖) :
    |amount B p J w k + ∑ i, w i * ⟪J i,U i⟫| ≤
      ε * Real.sqrt (Fintype.card ι) * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  rw [amount,←parcel_work B hJ U,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (parcel_total B p hJ) hε)
  simp only [←sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => parcel_error B p k U hU r i j)

end UniqueCFT.Rigidity.Velocity.Circuit
end
