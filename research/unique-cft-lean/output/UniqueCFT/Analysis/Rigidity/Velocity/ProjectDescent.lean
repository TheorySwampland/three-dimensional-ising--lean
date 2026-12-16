module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectGroup
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic expenditure of a succession of weighted projections.
Only the active sets have to contain the comparison velocity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v x y z : E} {L t : ℝ}

theorem Body.patch_descent (B : Body E) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : z-L • x ∈ B.carrier) (u : E) :
    ‖B.patch L t x u-z‖^2 + t*‖B.adjust L x u-u‖^2 ≤ ‖u-z‖^2 := by
  let d := B.adjust L x u-u
  have hd : ‖d‖^2 ≤ -⟪u-z,d⟫ := by
    have hh := B.normal (u-L • x) hz
    rw [← neg_sub (B.project _) (u-L • x),← B.adjust_gap,
      show z-L • x-B.project (u-L • x) = -(u-z)-d by
        unfold d Body.adjust; module,inner_neg_left,inner_sub_right,inner_neg_right,
      real_inner_self_eq_norm_sq,real_inner_comm (u-z) _] at hh
    change -(-⟪u-z,d⟫ - ‖d‖^2) ≤ 0 at hh
    linarith only [hh]
  rw [show B.patch L t x u-z = u-z + t • d by unfold d Body.patch interpolate; module,
    norm_add_sq_real,real_inner_smul_right,norm_smul_of_nonneg ht.1,mul_pow]
  change _ + t*‖d‖^2 ≤ _
  have hs : t^2 ≤ t := by simpa only [sq,one_mul] using mul_le_mul_of_nonneg_right ht.2 ht.1
  linarith only [mul_le_mul_of_nonneg_left hd ht.1,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖d‖)]

namespace Pass

variable {p : List (Pass E)}

def active (p : List (Pass E)) (x z : E) : Prop :=
  ∀ a ∈ p, 0 < a.weight x → z-a.slope • (x-a.center) ∈ a.ball.carrier

def spend : List (Pass E) → E → E → ℝ
  | [], _, _ => 0
  | a :: p, x, u => a.weight x * a.residual x u ^ 2 + spend p x (a.step x u)

theorem spend_nonneg (p : List (Pass E)) (x u : E) : 0 ≤ spend p x u := by
  induction p generalizing u with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (mul_nonneg (a.bounds x).1 (sq_nonneg _)) (ih _)

theorem descent_active (h : active p x z) (u : E) :
    ‖run p x u-z‖^2 + spend p x u ≤ ‖u-z‖^2 := by
  induction p generalizing u with
  | nil => simp only [run,spend,add_zero,le_refl]
  | cons a p ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (a.step x u)
    rw [run,spend]
    rcases (a.bounds x).1.eq_or_lt with he | he
    · rw [← he,zero_mul,zero_add]
      rw [a.step_off he.symm] at ht ⊢
      exact ht
    have hd : ‖a.step x u-z‖^2 + a.weight x * a.residual x u ^ 2 ≤ ‖u-z‖^2 :=
      a.ball.patch_descent (a.bounds x) (h a List.mem_cons_self he) u
    linarith only [ht,hd]

theorem descent (h : holds p x z) (u : E) :
    ‖run p x u-z‖^2 + spend p x u ≤ ‖u-z‖^2 :=
  descent_active (fun a ha _ => h a ha) u

theorem spend_le (h : active p x z) (u : E) : spend p x u ≤ ‖u-z‖^2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (descent_active h u)

end Pass
end UniqueCFT.Rigidity.Velocity
end
