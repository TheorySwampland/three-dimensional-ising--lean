module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogStage
public import UniqueCFT.Analysis.Rigidity.Velocity.LogSample
public import UniqueCFT.Analysis.Rigidity.Velocity.LogRadius

/-! Sequential logarithmic choices on one common ball. The outer
radius for normalization can be decreased after all constants have
been fixed, retaining the earlier extension depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {I : Type u} [Fintype I] {ε : ℝ}

theorem frequency_ball (κ : Type u) [Fintype κ] (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : I → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (frequencyRule F C) n p).Nonempty := by
  apply frequency_extension
  intro J hJ
  obtain ⟨C,hC,r,hr,h⟩ := sample (ι := J) hF hz hn
  refine ⟨C,hC,r,hr,fun p hp => ?_⟩
  obtain ⟨V,he,hv,hd⟩ := h p hp
  exact ⟨V,fun i => ⟨hv i,he i⟩,hd⟩

theorem frequency_deep (κ : Type u) [Fintype κ] (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, Deep C ε r ∧
      ∀ p : I → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (frequencyRule F C) n p).Nonempty := by
  obtain ⟨C,hC,s,hs,h⟩ := frequency_ball (I := I) κ hF hz hn n
  obtain ⟨R,hR,hh⟩ := deep (zero_le_one.trans hC) hε
  refine ⟨C,hC,min s R,lt_min hs hR,fun r hr =>
    ⟨hh r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩,fun p hp => ?_⟩⟩
  have hb : closedBall (0:E) r ⊆ closedBall 0 s :=
    closedBall_subset_closedBall (hr.2.trans (min_le_left _ _))
  exact (h p (fun i => hb (hp i))).mono (stage_mono hb)

end UniqueCFT.Rigidity.Velocity.LogBound
end
