module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScalePairHelly
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleLogFinite

/-! Simultaneous comparison on all pairs of concentric balls with
one center velocity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

theorem pair_scales (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∃ u : E, ∀ r ∈ Ioc (0:ℝ) R, ∀ s ∈ Ioc (0:ℝ) R,
        ∃ k ∈ candidates F C ε r x u, ∃ l ∈ candidates F C ε s x u,
          k ≤ l + ε + ε*max (Real.log s-Real.log r) 0 := by
  obtain ⟨C,hC,R,hR,h⟩ := finite_log_scales (PairOuter E) (PairInner E) hF hz hn hε
  exact ⟨C,hC,R,hR,fun x hx => pair_scales_of_finite (h x hx)⟩

end UniqueCFT.Rigidity.Velocity.Ball
end
