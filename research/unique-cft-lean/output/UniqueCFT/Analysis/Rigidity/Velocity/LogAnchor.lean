module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogRefine
public import UniqueCFT.Analysis.Rigidity.Velocity.RateNearest

/-! Choose a single radial speed for a finite set of old points.
Each additional point can then be assigned one velocity compatible
with every old point, retaining the promised remaining extensions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] [Nonempty ι]
    {S : Set E} {F : E → ℝ} {C ε : ℝ} {k : ℕ} {p V : ι → E}

def Anchors (S : Set E) (F : E → ℝ) (C ε : ℝ) (k : ℕ) (p V : ι → E)
    (u : ℝ → ℝ) : Prop :=
  Blend u C ε ∧ (∀ i j, ‖(V j-V i)-Blend.ray u (p j-p i)‖ ≤ 2*ε*‖p j-p i‖) ∧
  ∀ y ∈ S, ∃ v : E, Sum.elim V (fun _ : Unit => v) ∈
    stage Bool S (logRule F C ε) k (Sum.elim p (fun _ : Unit => y)) ∧
      ∀ i, ‖(v-V i)-Blend.ray u (y-p i)‖ ≤ 8*ε*‖y-p i‖

theorem log_anchors (hC : 1 ≤ C) (hε : 0 ≤ ε) (hp : ∀ i, p i ∈ S)
    (h : V ∈ stage Bool S (logRule F C ε) (k+1) p) :
    ∃ u, Anchors S F C ε k p V u := by
  obtain ⟨u,hu,he⟩ := log_refine hC hε h
  have hg (i j) : ‖(V j-V i)-Blend.ray u (p j-p i)‖ ≤ 2*ε*‖p j-p i‖ := by
    obtain ⟨v,hv,hg⟩ := he i (p j) (hp j)
    have hl : link C (p j) (p j) (V j) v :=
      (stage_start hv).1.pair (.inl j) (.inr ())
    have h₀ : ‖v-V j‖ ≤ 0 := by simpa only [sub_self,norm_zero,mul_zero] using hl.2
    have hh : v = V j := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₀ (norm_nonneg _)))
    rwa [hh] at hg
  exact ⟨u,hu,hg,fun y hy => hu.simultaneous_fit hε hg (fun i => he i y hy)⟩

theorem anchor_ball (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (k : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      ∃ (V : ι → E) (u : ℝ → ℝ), Linked F C ε p V ∧
        Anchors (closedBall 0 r) F C ε k p V u := by
  obtain ⟨C,hC,r,hr,h⟩ := log_extension (I := ι) Bool hF hz hn hε (k+1)
  refine ⟨C,hC,r,hr,fun p hp => ?_⟩
  obtain ⟨V,hv⟩ := h p hp
  obtain ⟨u,hu⟩ := log_anchors hC hε.le hp hv
  exact ⟨V,u,(stage_start hv).1,hu⟩

end UniqueCFT.Rigidity.Velocity
end
