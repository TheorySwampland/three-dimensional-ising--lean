module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectResidual
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Quadratic variation for a row of projections with a common
slope. The witnesses need only apply to the union of the two active
families. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Real
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y u v z w : E} {k D : ℝ} {p : List (Pass E)}

def comparison (p : List (Pass E)) (x y z : E) : Prop :=
  ∀ a ∈ p, 0 < a.weight x ∨ 0 < a.weight y →
    z-a.slope • (x-a.center) ∈ a.ball.carrier

private theorem step_center (a : Pass E) (x u : E) :
    a.step x u-a.slope • (x-a.center) =
      interpolate (a.weight x) (u-a.slope • (x-a.center))
        (a.ball.project (u-a.slope • (x-a.center))) := by
  unfold step Body.patch interpolate Body.adjust
  module

theorem step_square (a : Pass E) (hu : a.residual x u ≤ D) (hv : a.residual y v ≤ D) :
    ‖a.step y v-a.step x u-a.slope • (y-x)‖^2 ≤
      ‖v-u-a.slope • (y-x)‖^2 + 4*(√(a.weight y)-√(a.weight x))^2*D^2 := by
  rw [residual,Body.adjust_gap,norm_sub_rev] at hu hv
  have h := a.ball.relaxed_square (a.bounds x) (a.bounds y) _ _ hu hv
  rw [← step_center,← step_center,sub_sub_sub_comm,← smul_sub,
    sub_sub_sub_cancel_right,sub_sub_sub_comm v,← smul_sub,sub_sub_sub_cancel_right] at h
  exact h

private theorem residual_control (a : Pass E)
    (hx : z-a.slope • (x-a.center) ∈ a.ball.carrier) (hu : ‖u-z‖ ≤ D) :
    a.residual x u ≤ D ∧ ‖a.step x u-z‖ ≤ D := by
  refine ⟨(a.ball.adjust_near hx).trans ?_,?_⟩
  · rwa [norm_sub_rev]
  exact (active_near (p := [a]) (x := x) (z := z)
    (fun b hb _ => by rwa [List.mem_singleton.mp hb]) _).trans hu

theorem run_square (hk : ∀ a ∈ p, a.slope = k)
    (hx : comparison p x y z) (hy : comparison p y x w)
    (hu : ‖u-z‖ ≤ D) (hv : ‖v-w‖ ≤ D) :
    ‖run p y v-run p x u-k • (y-x)‖^2 ≤
      ‖v-u-k • (y-x)‖^2 + 4*variationSq p x y*D^2 := by
  induction p generalizing u v with
  | nil => simp [run,variationSq]
  | cons a p ih =>
    have h {u v : E} := ih (u := u) (v := v) (fun b hb => hk b (List.mem_cons_of_mem _ hb))
      (fun b hb => hx b (List.mem_cons_of_mem _ hb))
      (fun b hb => hy b (List.mem_cons_of_mem _ hb))
    rw [run,run,variationSq]
    by_cases ha : 0 < a.weight x ∨ 0 < a.weight y
    · obtain ⟨hr,hr'⟩ := residual_control a (hx a List.mem_cons_self ha) hu
      obtain ⟨hs,hs'⟩ := residual_control a (hy a List.mem_cons_self ha.symm) hv
      have he := a.step_square hr hs
      rw [hk a List.mem_cons_self] at he
      exact (h hr' hs').trans (by linarith only [he])
    have hx₀ := (a.bounds x).1.antisymm (le_of_not_gt (fun hh => ha (.inl hh)))
    have hy₀ := (a.bounds y).1.antisymm (le_of_not_gt (fun hh => ha (.inr hh)))
    rw [a.step_off hx₀.symm,a.step_off hy₀.symm,← hx₀,← hy₀,sub_self]
    rw [zero_pow (by decide : 2 ≠ 0),zero_add]
    exact h hu hv

end UniqueCFT.Rigidity.Velocity.Pass
end
