module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A projection bound on geometric packets suffices for the shell
estimate. There is no dependence on the length of a packet family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Real Finset Circuit Metric

def ProjectionBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ N : ℕ, ∃ K ≥ (0:ℝ), ∀ (p : ℕ → E) (l : ℕ → ℝ) (n : ℕ),
    (∀ i ≤ n, ‖p i‖ ≤ 1) → (∀ i, 0 ≤ l i) → l n = 0 →
      ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ), Resolution p l N K u ∧
        packetLoss p (jumps p l n) u ≤ K * energy p l n

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem ProjectionBound.arc (h : ProjectionBound E) : ArcBound E := by
  obtain ⟨N,K,hK,h⟩ := h
  have hr : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨N,log 2 + (N+4:ℝ)*K,by positivity,?_⟩
  intro p l n hp hl hn
  obtain ⟨m,u,hu,hL⟩ := h p l n hp hl hn
  have hd (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) : ‖p j-p i‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [hp i hi,hp j hj])
  have he : 0 ≤ energy p l n :=
    sum_nonneg fun i _ => mul_nonneg (hl i) (sq_nonneg _)
  have hk : K ≤ log 2 + (N+4:ℝ)*K := by
    linarith only [hr,hK,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hK]
  refine ⟨m,u,⟨hu.nonneg,hu.full,hu.size,hu.net,hu.cost.trans
    (mul_le_mul_of_nonneg_right hk he)⟩,?_⟩
  refine (hu.log_le hl hn (by norm_num) hd).trans ?_
  unfold projectionMass
  linarith only [hL,mul_le_mul_of_nonneg_left hu.cost (by positivity : (0:ℝ) ≤ N+3)]

theorem ProjectionBound.mild (h : ProjectionBound E)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ r > (0:ℝ), Chain.MildSpeed (closedBall (0:E) r) F 2 :=
  h.arc.mild hF hz hn

end UniqueCFT.Rigidity.Velocity.Shell
end
