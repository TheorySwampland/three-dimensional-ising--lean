module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogSample
public import UniqueCFT.Analysis.Rigidity.Velocity.LogMax

/-! A finite sample in the full ball, including the origin. The
logarithmic rate of each chord depends on its length and the larger
of its endpoint radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {F : E → ℝ} {ε : ℝ}

theorem global_sample (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 R) →
      ∃ U : ι → E, (∀ i, 0 ≤ fderiv ℝ F (p i) (U i)) ∧
      (∀ i, ‖U i-p i‖ ≤ ε*‖p i‖) ∧
      ∀ i j, ‖U j-U i-(Real.log ‖p j-p i‖/Real.log (max ‖p i‖ ‖p j‖)) • (p j-p i)‖ ≤
        ε * ‖p j-p i‖ := by
  obtain ⟨C,hC,R,hR,hs⟩ := sample (ι := ι) hF hz hn
  have hc := zero_le_one.trans hC
  obtain ⟨s,h₀,hd⟩ := deep hc hε
  refine ⟨min R s,lt_min hR h₀,fun p hp => ?_⟩
  have hh (i : ι) (hi : 0 < ‖p i‖) : Deep C ε ‖p i‖ :=
    hd _ ⟨hi,(mem_closedBall_zero_iff.mp (hp i)).trans (min_le_right _ _)⟩
  obtain ⟨V,hV,hx,he⟩ := hs p fun i => closedBall_subset_closedBall (min_le_left _ _) (hp i)
  refine ⟨fun i => normalize (p i) (V i),fun i => ?_,fun i => ?_,
    fun i j => residual hc (hh i) (hh j) (hx i) (hx j) (he i j)⟩
  · by_cases hi : p i = 0
    · simp [hi,normalize,frequency]
    exact (hh i (norm_pos_iff.mpr hi)).eval (hV i)
  by_cases hi : p i = 0
  · simp [hi,normalize,frequency]
  exact (hh i (norm_pos_iff.mpr hi)).vertex ⟨by linarith only [norm_nonneg (p i)],le_rfl⟩ (hx i)

end UniqueCFT.Rigidity.Velocity.LogBound
end
