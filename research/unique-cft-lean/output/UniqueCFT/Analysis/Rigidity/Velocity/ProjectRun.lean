module

public import UniqueCFT.Analysis.Rigidity.Velocity.Switch
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sequence of projected corrections in order of increasing slope.
The charge for a changing cutoff can be taken at either endpoint. It
vanishes for a common cutoff no matter how large the correction is. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

structure Pass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ball : Body E
  center : E
  slope : ℝ
  weight : E → ℝ
  bounds : ∀ x, weight x ∈ Icc (0:ℝ) 1

namespace Pass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v x y : E} {L M m δ : ℝ} {p : List (Pass E)}

def step (a : Pass E) (x u : E) : E :=
  a.ball.patch a.slope (a.weight x) (x-a.center) u

def residual (a : Pass E) (x u : E) : ℝ :=
  ‖a.ball.adjust a.slope (x-a.center) u - u‖

def toll (a : Pass E) (x y u v : E) : ℝ :=
  |a.weight y - a.weight x| * min (a.residual x u) (a.residual y v)

def run : List (Pass E) → E → E → E
  | [], _, u => u
  | a :: p, x, u => run p x (a.step x u)

def cost : List (Pass E) → E → E → E → E → ℝ
  | [], _, _, _, _ => 0
  | a :: p, x, y, u, v => a.toll x y u v + cost p x y (a.step x u) (a.step y v)

def ordered : ℝ → ℝ → List (Pass E) → Prop
  | L, M, [] => L ≤ M
  | L, M, a :: p => L ≤ a.slope ∧ ordered a.slope M p

theorem step_gap (a : Pass E) (x u : E) :
    ‖a.step x u-u‖ = a.weight x*a.residual x u := by
  rw [step,Body.patch_gap,abs_of_nonneg (a.bounds x).1,residual]

theorem step_fixed (a : Pass E) (h : u-a.slope • (x-a.center) ∈ a.ball.carrier) :
    a.step x u = u := a.ball.patch_fixed _ h

theorem step_off (a : Pass E) (h : a.weight x = 0) (u : E) : a.step x u = u := by
  rw [step,h,Body.patch_zero]

theorem step_on (a : Pass E) (h : a.weight x = 1) (u : E) :
    a.step x u-a.slope • (x-a.center) ∈ a.ball.carrier := by
  rw [step,h,Body.patch_one]
  apply Body.adjust_mem

private theorem estimate_right (a : Pass E) (x y u v : E) :
    ‖a.step y v - a.step x u - a.slope • (y-x)‖ ≤ ‖v-u-a.slope • (y-x)‖ +
      |a.weight y-a.weight x| * a.residual y v := by
  let U := a.ball.adjust a.slope (x-a.center) u
  let V := a.ball.adjust a.slope (y-a.center) v
  have hv : ‖V-U-a.slope • (y-x)‖ ≤ ‖v-u-a.slope • (y-x)‖ := by
    unfold U V
    rw [Body.adjust,Body.adjust,add_sub_add_comm,← smul_sub,sub_sub_sub_cancel_right,
      add_sub_cancel_left]
    apply (a.ball.nonexpansive _ _).trans
    rw [sub_sub_sub_comm,← smul_sub,sub_sub_sub_cancel_right]
  have he : a.step y v - a.step x u - a.slope • (y-x) =
      ((1-a.weight x) • (v-u-a.slope • (y-x)) +
      a.weight x • (V-U-a.slope • (y-x))) + (a.weight y-a.weight x) • (V-v) := by
    unfold step Body.patch interpolate U V
    module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg (sub_nonneg.mpr (a.bounds x).2),
      norm_smul_of_nonneg (a.bounds x).1]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (a.bounds x).1)).trans_eq (by ring)
  rw [norm_smul,Real.norm_eq_abs]
  exact le_rfl

theorem estimate (a : Pass E) (x y u v : E) :
    ‖a.step y v - a.step x u - a.slope • (y-x)‖ ≤
      ‖v-u-a.slope • (y-x)‖ + a.toll x y u v := by
  unfold toll
  rcases le_total (a.residual y v) (a.residual x u) with h|h
  · rw [min_eq_right h]
    exact a.estimate_right x y u v
  rw [min_eq_left h,abs_sub_comm,
    show a.step y v - a.step x u - a.slope • (y-x) =
      -(a.step x u - a.step y v - a.slope • (x-y)) by module,
    show v-u-a.slope • (y-x) = -(u-v-a.slope • (x-y)) by module,norm_neg,norm_neg]
  exact a.estimate_right y x v u

private theorem raise_slope (x y u v : E) (hl : L ≤ M) :
    ‖v-u-M • (y-x)‖ ≤ ‖v-u-L • (y-x)‖ + (M-L)*‖y-x‖ := by
  rw [show v-u-M • (y-x) = v-u-L • (y-x) - (M-L) • (y-x) by module]
  apply (norm_sub_le _ _).trans
  rw [norm_smul_of_nonneg (sub_nonneg.mpr hl)]

theorem run_estimate (h : ordered L M p) (x y u v : E) :
    ‖run p y v - run p x u - M • (y-x)‖ ≤
      ‖v-u-L • (y-x)‖ + (M-L)*‖y-x‖ + cost p x y u v := by
  induction p generalizing L u v with
  | nil => simpa only [run,cost,add_zero] using raise_slope x y u v h
  | cons a p ih =>
    rw [ordered] at h
    rw [run,run,cost]
    refine (ih h.2 _ _).trans ?_
    linarith only [a.estimate x y u v,raise_slope x y u v h.1]

theorem run_increment (h : ordered L M p) (hi : Increment L m x y u v)
    (hc : cost p x y u v ≤ δ*‖y-x‖) :
    Increment M (m-δ) x y (run p x u) (run p y v) := by
  unfold Increment at hi ⊢
  refine (run_estimate h x y u v).trans ?_
  linarith only [hi,hc]

theorem run_nonexpansive (p : List (Pass E)) (x u v : E) :
    ‖run p x v - run p x u‖ ≤ ‖v-u‖ := by
  induction p generalizing u v with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [run,run]
    refine (ih _ _).trans ?_
    simpa [toll] using a.estimate x x u v

theorem run_fixed (h : ∀ a ∈ p, u-a.slope • (x-a.center) ∈ a.ball.carrier) :
    run p x u = u := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [run,a.step_fixed (h a List.mem_cons_self)]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem run_append (p q : List (Pass E)) (x u : E) :
    run (p ++ q) x u = run q x (run p x u) := by
  induction p generalizing u with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append,run,ih]

end Pass
end UniqueCFT.Rigidity.Velocity
end
