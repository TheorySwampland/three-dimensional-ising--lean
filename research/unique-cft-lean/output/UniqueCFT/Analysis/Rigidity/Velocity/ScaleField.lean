module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScalePair
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleBlend
public import UniqueCFT.Analysis.Rigidity.Velocity.BallAffine

/-! Each center in a common ball admits a single angularly
isotropic velocity profile on all concentric balls. The fitted
point velocities satisfy the original differential inequalities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε R : ℝ} {x y u : E} {b : ℝ → ℝ}

theorem Profile.positive (h : Profile F C ε R x u b) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (hy : y ∈ closedBall x R) :
    ∃ v ∈ body F C y, link C x y (-u) v ∧
      ‖(v-(-u))-b (Real.log ‖y-x‖) • (y-x)‖ ≤ 2*ε*‖y-x‖ :=
  Fitted.positive (b := (u,b (Real.log ‖y-x‖))) (r := ‖y-x‖) (ε := 2*ε)
    (h.at_point hz hy) hn

theorem Profile.halfspace (h : Profile F C ε R x u b) (hz : F 0 = 0)
    (hy : y ∈ closedBall x R) :
    F y ≤ fderiv ℝ F y (-u + b (Real.log ‖y-x‖) • (y-x)) +
      ‖fderiv ℝ F y‖ * (2*ε*‖y-x‖) :=
  Fitted.halfspace (b := (u,b (Real.log ‖y-x‖))) (r := ‖y-x‖) (ε := 2*ε)
    (h.at_point hz hy)

variable [FiniteDimensional ℝ E]

theorem blend_scales (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∃ u b, Profile F C ε R x u b := by
  obtain ⟨C,hC,R,hR,h⟩ := pair_scales hF hz hn hε
  refine ⟨C,hC,R,hR,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := h x hx
  exact ⟨u,blend_of_pairs hC hε.le hR hu⟩

theorem center_rates (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∃ u ∈ body F C x, ∃ b, Blend b C ε ∧
        ∀ y ∈ closedBall (0:E) R, (∃ v ∈ body F C y, link C x y u v ∧
          ‖(v-u)-b (Real.log ‖y-x‖) • (y-x)‖ ≤ 2*ε*‖y-x‖) ∧
          F y ≤ fderiv ℝ F y (u + b (Real.log ‖y-x‖) • (y-x)) +
            ‖fderiv ℝ F y‖ * (2*ε*‖y-x‖) := by
  obtain ⟨C,hC,R,hR,h⟩ := blend_scales hF hz hn hε
  refine ⟨C,hC,R/2,half_pos hR,fun x hx => ?_⟩
  obtain ⟨u,b,hb⟩ := h x (closedBall_subset_closedBall (half_le_self hR.le) hx)
  refine ⟨-u,hb.1.positive hn,b,hb.2.1,fun y hy => ?_⟩
  have hs : y ∈ closedBall x R := by
    apply mem_closedBall.mpr
    refine (dist_triangle_right y x 0).trans ?_
    exact (add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hx)).trans_eq (add_halves R)
  exact ⟨hb.positive hz hn hs,hb.halfspace hz hs⟩

end UniqueCFT.Rigidity.Velocity.Ball
end
