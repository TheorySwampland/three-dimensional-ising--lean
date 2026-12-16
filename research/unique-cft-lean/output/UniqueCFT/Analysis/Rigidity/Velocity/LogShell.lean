module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogSample
public import UniqueCFT.Analysis.Rigidity.Velocity.LogRadius

/-! A prescribed rate on every chord of a fixed finite sample.
The annulus may be moved arbitrarily near zero. The same constants
work on all small annuli. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {F : E → ℝ} {ε : ℝ}

theorem shell_log (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, ∀ p : ι → E,
      (∀ i, ‖p i‖ ≤ R ∧ |Real.log ‖p i‖-Real.log r| ≤ 3) →
      ∃ U : ι → E, (∀ i, 0 ≤ fderiv ℝ F (p i) (U i)) ∧
      (∀ i, ‖U i-p i‖ ≤ ε*‖p i‖) ∧
      ∀ i j, ‖U j-U i-(Real.log ‖p j-p i‖/Real.log r) • (p j-p i)‖ ≤ ε * ‖p j-p i‖ := by
  obtain ⟨C,hC,R,hR,hs⟩ := sample (ι := ι) hF hz hn
  obtain ⟨s,h₀,hd⟩ := deep (zero_le_one.trans hC) hε
  refine ⟨min R s,lt_min hR h₀,fun r hr p hp => ?_⟩
  have hh := hd r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
  obtain ⟨V,hV,hx,he⟩ := hs p fun i =>
    mem_closedBall_zero_iff.mpr ((hp i).1.trans (min_le_left _ _))
  exact ⟨fun i => divide r (V i),fun i => hh.eval (hV i),
    fun i => hh.vertex_log (hp i).2 (hx i),fun i j => hh.edge (he i j)⟩

theorem shell (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, ∀ p : ι → E,
      (∀ i, r/4 ≤ ‖p i‖ ∧ ‖p i‖ ≤ r) →
      ∃ U : ι → E, (∀ i, 0 ≤ fderiv ℝ F (p i) (U i)) ∧
      (∀ i, ‖U i-p i‖ ≤ ε*‖p i‖) ∧
      ∀ i j, ‖U j-U i-(Real.log ‖p j-p i‖/Real.log r) • (p j-p i)‖ ≤ ε * ‖p j-p i‖ := by
  obtain ⟨C,hC,R,hR,hs⟩ := sample (ι := ι) hF hz hn
  obtain ⟨s,h₀,hd⟩ := deep (zero_le_one.trans hC) hε
  refine ⟨min R s,lt_min hR h₀,fun r hr p hp => ?_⟩
  have hh := hd r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
  obtain ⟨V,hV,hx,he⟩ := hs p fun i =>
    mem_closedBall_zero_iff.mpr ((hp i).2.trans (hr.2.trans (min_le_left _ _)))
  exact ⟨fun i => divide r (V i),fun i => hh.eval (hV i),
    fun i => hh.vertex (hp i) (hx i),fun i j => hh.edge (he i j)⟩

end UniqueCFT.Rigidity.Velocity.LogBound
end
