module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitFixed
public import UniqueCFT.Analysis.Rigidity.Velocity.LogShell
import Mathlib.Tactic.Linarith

/-! A single explicit logarithmic rate works for every small packet
of the path. There is no lower bound on its nonzero chord lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

theorem shell_fits (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, ∀ {n : ℕ} {p : ℕ → E},
      (∀ i ≤ n, r/4 ≤ ‖p i‖ ∧ ‖p i‖ ≤ r) → ∀ {w : Fin (n+1) → ℝ}, size w ≤ N →
      Fits F 3 ε p w (fun d => 2 * (Real.log d / Real.log r)) := by
  let δ := min (ε/2) (1/2)
  obtain ⟨R,hR,h⟩ := LogBound.shell (ι := Fin N) hF hz hn
    (show 0 < δ from lt_min (half_pos hε) (by norm_num))
  refine ⟨R,hR,fun r hr _ _ hp _ hw => ?_⟩
  exact fixed_fits (S := {x : E | r/4 ≤ ‖x‖ ∧ ‖x‖ ≤ r})
    (k := fun d => Real.log d / Real.log r) (min_le_right _ _)
    (by linarith only [show δ ≤ ε/2 from min_le_left _ _]) (h r hr) hp hw

theorem log_shell_fits (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, ∀ {n : ℕ} {p : ℕ → E},
      (∀ i ≤ n, ‖p i‖ ≤ R ∧ |Real.log ‖p i‖-Real.log r| ≤ 3) →
      ∀ {w : Fin (n+1) → ℝ}, size w ≤ N →
      Fits F 3 ε p w (fun d => 2 * (Real.log d / Real.log r)) := by
  let δ := min (ε/2) (1/2)
  obtain ⟨R,hR,h⟩ := LogBound.shell_log (ι := Fin N) hF hz hn
    (show 0 < δ from lt_min (half_pos hε) (by norm_num))
  refine ⟨R,hR,fun r hr _ _ hp _ hw => ?_⟩
  exact fixed_fits (S := {x : E | ‖x‖ ≤ R ∧ |Real.log ‖x‖-Real.log r| ≤ 3})
    (k := fun d => Real.log d / Real.log r) (min_le_right _ _)
    (by linarith only [show δ ≤ ε/2 from min_le_left _ _]) (h r hr) hp hw

end UniqueCFT.Rigidity.Velocity.Circuit
end
