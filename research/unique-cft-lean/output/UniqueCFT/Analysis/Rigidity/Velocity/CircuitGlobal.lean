module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitShell
public import UniqueCFT.Analysis.Rigidity.Velocity.LogGlobal

/-! All sparse packets of the path admit one common rate depending
only on the chord and the larger endpoint norm. Both zero endpoints
and zero chords are permitted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def logRate (x y : E) : ℝ := 2 * (Real.log ‖y-x‖ / Real.log (max ‖x‖ ‖y‖))

variable [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

theorem global_fits (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ {n : ℕ} {p : ℕ → E},
      (∀ i ≤ n, p i ∈ closedBall 0 R) →
      ∀ {w : Fin (n+1) → ℝ}, size w ≤ N → EdgeFits F 3 ε p w logRate := by
  let δ := min (ε/2) (1/2)
  obtain ⟨R,hR,h⟩ := LogBound.global_sample (ι := Fin N) hF hz hn
    (show 0 < δ from lt_min (half_pos hε) (by norm_num))
  refine ⟨R,hR,fun {_ _} hp {_} hw => ?_⟩
  exact fixed_edge_fits (K := fun x y => Real.log ‖y-x‖ / Real.log (max ‖x‖ ‖y‖))
    (min_le_right _ _) (by linarith only [show δ ≤ ε/2 from min_le_left _ _]) h hp hw

end UniqueCFT.Rigidity.Velocity.Circuit
end
