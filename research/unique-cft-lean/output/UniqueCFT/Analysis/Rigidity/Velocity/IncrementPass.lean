module

public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementTube
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectRun
import Mathlib.Tactic.Linarith

/-! For each sample we may start at a different constant slope and
use a different projection schedule. Only the endpoint slope and
the reserved positive increment are common to all samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {S : Set E} {L m t a : ℝ} {p : List (Pass E)} {x y : E}

theorem run_affine (h : ordered t L p)
    (hc : cost p x y (t • x) (t • y) ≤ (t-m)*‖y-x‖ + a) :
    ‖run p y (t • y)-run p x (t • x)-L • (y-x)‖ ≤ (L-m)*‖y-x‖ + a := by
  refine (run_estimate h x y (t • x) (t • y)).trans ?_
  rw [← smul_sub,sub_self,norm_zero]
  linarith only [hc]

def Schedule (F : E → ℝ) (S : Set E) (L m : ℝ) : Prop :=
  ∀ s : Finset E, (s : Set E) ⊆ S → 0 ∈ s →
    ∀ a > (0:ℝ), ∃ (t C : ℝ) (p : List (Pass E)), ordered t L p ∧
      (∀ x ∈ s, run p x (t • x) ∈ tube F C a x) ∧
      ∀ x ∈ s, ∀ y ∈ s, cost p x y (t • x) (t • y) ≤ (t-m)*‖y-x‖ + a

theorem finite_tests (h : Schedule F S L m) : Increment.FiniteTests F S L m := by
  refine Increment.tube_tests fun s hs hz a ha => ?_
  obtain ⟨t,C,p,ho,hp,hc⟩ := h s hs hz a ha
  exact ⟨fun x => run p x (t • x),C,hp,fun x hx y hy => run_affine ho (hc x hx y hy)⟩

theorem analytic_motion (h : ∀ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ),
    AnalyticAt ℝ F 0 → F 0 = 0 → (∀ x, 0 ≤ F x) →
    ∃ L m r : ℝ, 0 < m ∧ 0 < r ∧ Schedule F (closedBall 0 r) L m) :
    Chain.AnalyticMotion := by
  refine Increment.analytic_motion fun d F hF hz hn => ?_
  obtain ⟨L,m,r,hm,hr,hs⟩ := h d F hF hz hn
  exact ⟨L,m,r,hm,hr,finite_tests hs⟩

end UniqueCFT.Rigidity.Velocity.Pass
end
