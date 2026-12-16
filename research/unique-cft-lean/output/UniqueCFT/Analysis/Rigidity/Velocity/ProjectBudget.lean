module

public import UniqueCFT.Analysis.Rigidity.Velocity.VariableClip
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With a budget D at a point, cap a projected displacement at
weight times D, then add that cap to the budget. The next full
projection therefore still reaches any set that was initially
within the original budget. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L m a b D K A : ℝ} {x y u v z : E} {T : Set E}

variable (p : Pass E)

def allowance (x : E) (a : ℝ) := p.weight x * a

def trim (x : E) (a : ℝ) (u : E) :=
  p.ball.clipped p.slope (p.allowance x a) (x-p.center) u

def feeds (x : E) (T : Set E) :=
  0 < p.weight x → ∀ v, v-p.slope • (x-p.center) ∈ p.ball.carrier → v ∈ T

def reaches (x z : E) (D : ℝ) :=
  p.weight x = 1 ∧ ∃ v, v-p.slope • (x-p.center) ∈ p.ball.carrier ∧ ‖v-z‖ ≤ D

theorem allowance_mem (x : E) (ha : 0 ≤ a) : p.allowance x a ∈ Icc (0:ℝ) a :=
  ⟨mul_nonneg (p.bounds x).1 ha,mul_le_of_le_one_left ha (p.bounds x).2⟩

theorem trim_zero (h : p.weight x = 0) (u : E) :
    p.trim x a u = u := by rw [trim,allowance,h,zero_mul,Body.clipped_zero]

theorem trim_move (ha : 0 ≤ a) (hu : ‖u-z‖ ≤ a-D) :
    ‖p.trim x a u-z‖ ≤ a+p.allowance x a-D := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
    ((add_le_add (p.ball.clipped_control (p.allowance_mem x ha).1 _ _ _) hu).trans_eq (by ring))

theorem trim_mem (ht : Convex ℝ T) (ha : 0 ≤ a) (hp : p.feeds x T)
    (hu : u ∈ T) : p.trim x a u ∈ T := by
  rcases (p.bounds x).1.eq_or_lt with hh|hh
  · rwa [p.trim_zero hh.symm]
  exact p.ball.clipped_convex ht hu
    (hp hh _ (p.ball.adjust_mem _ _ _)) (p.allowance_mem x ha).1

theorem trim_hits (hp : p.feeds x T) (hr : p.reaches x z D)
    (hu : ‖u-z‖ ≤ a-D) : p.trim x a u ∈ T := by
  rcases hr with ⟨hw,v,hv,hv'⟩
  have hd : ‖v-u‖ ≤ a := by
    apply (norm_sub_le_norm_sub_add_norm_sub v z u).trans
    rw [norm_sub_rev z u]
    linarith only [hv',hu]
  rw [trim,allowance,hw,one_mul,p.ball.clipped_eq ((p.ball.adjust_near hv).trans hd)]
  exact hp (by rw [hw]; exact zero_lt_one) _ (p.ball.adjust_mem _ _ _)

theorem allowance_change (ha : 0 ≤ a) (hd : a ≤ A)
    (hw : |p.weight y-p.weight x| ≤ K*‖y-x‖)
    (he : |b-a| ≤ A*K*‖y-x‖) :
    |p.allowance y b-p.allowance x a| ≤ (2*A*K)*‖y-x‖ := by
  rw [allowance,allowance,
    show p.weight y*b-p.weight x*a = p.weight y*(b-a)+(p.weight y-p.weight x)*a by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (p.bounds y).1,abs_of_nonneg ha]
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) (p.bounds y).2).trans he
  have h₂ := mul_le_mul hw hd ha ((abs_nonneg _).trans hw)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem trim_increment (hi : Increment L m x y u v) (hl : L ≤ p.slope)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |p.allowance y b-p.allowance x a| ≤ K*‖y-x‖) :
    Increment p.slope (m-K) x y (p.trim x a u) (p.trim y b v) := by
  have hh : Increment L m (x-p.center) (y-p.center) u v := by
    unfold Increment
    rwa [sub_sub_sub_cancel_right]
  have he := p.ball.clipped_variable hh hl (p.allowance_mem x ha).1
    (p.allowance_mem y hb).1 (δ := K) (by rwa [sub_sub_sub_cancel_right])
  unfold Increment at he
  rwa [sub_sub_sub_cancel_right] at he

end UniqueCFT.Rigidity.Velocity.Pass
end
