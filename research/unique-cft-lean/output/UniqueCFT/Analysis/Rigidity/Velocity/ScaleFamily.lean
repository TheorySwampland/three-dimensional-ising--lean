module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleFinite
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleHelly
public import UniqueCFT.Analysis.Rigidity.Velocity.BallAffine

/-! At a single base point choose one velocity for every radius.
It suffices to prescribe the velocities for finitely many radii and
a finite group of test points on each corresponding ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

theorem all_scales_fitted (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∃ u : E, Motion F C x u ∧ ∀ r ∈ Ioc (0:ℝ) R, ∃ k ∈ Icc (1:ℝ) C,
        ∀ y ∈ closedBall x r, Fitted F C ε r x y (u,k) := by
  have hs := simultaneous (sign_select (Concentric E (Outer E) (Outer (E × ℝ)) × ℝ))
  obtain ⟨C,hC,R,hR,h⟩ := finite_scales hs hF hz hn hε
  refine ⟨C,hC,R,hR,fun x hx => ?_⟩
  let J := fun r : ↥(Ioc (0:ℝ) R) => ↥(closedBall x r.val)
  let K := fun r (y : J r) => compatible F C ε r.val x y.val
  have hh (p : Outer E → ↥(Ioc (0:ℝ) R)) (q : ∀ a, Outer (E × ℝ) → J (p a)) :
      ∃ u : E, ∀ a, ∃ k : ℝ, ∀ b, (u,k) ∈ K (p a) (q a b) := by
    obtain ⟨u,hu⟩ := h x hx (fun a => (p a).val) (fun a => (p a).property)
      (fun a b => (q a b).val) (fun a b => (q a b).property)
    refine ⟨u,fun a => ?_⟩
    obtain ⟨k,hk,hf⟩ := hu a
    exact ⟨k,fun b => ⟨hk,hf b⟩⟩
  obtain ⟨u,hu⟩ := helly_groups (J := J) K
    (fun _ _ => compatible_convex _ _ _ _ _ _)
    (fun _ _ => compatible_compact _ _ _ _ _ _) hh
  obtain ⟨_,hu'⟩ := hu ⟨R,hR,le_rfl⟩
  refine ⟨u,(hu' ⟨x,mem_closedBall_self hR.le⟩).1.1,fun r hr => ?_⟩
  obtain ⟨k,hk⟩ := hu ⟨r,hr⟩
  exact ⟨k,(hk ⟨x,mem_closedBall_self hr.1.le⟩).1.2,fun y hy => (hk ⟨y,hy⟩).2⟩

theorem all_scales_affine (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∃ u ∈ body F C x, ∀ r ∈ Ioc (0:ℝ) R, ∃ k ∈ Icc (1:ℝ) C,
        ∀ y ∈ closedBall x r,
          (∃ v ∈ body F C y, link C x y u v ∧ ‖v-u-k • (y-x)‖ ≤ ε*r) ∧
          F y ≤ fderiv ℝ F y (u + k • (y-x)) + ‖fderiv ℝ F y‖ * (ε*r) := by
  obtain ⟨C,hC,R,hR,h⟩ := all_scales_fitted hF hz hn hε
  refine ⟨C,hC,R,hR,fun x hx => ?_⟩
  obtain ⟨u,hu,hf⟩ := h x hx
  refine ⟨-u,hu.positive hn,fun r hr => ?_⟩
  obtain ⟨k,hk,ht⟩ := hf r hr
  exact ⟨k,hk,fun y hy => ⟨(ht y hy).positive hn,(ht y hy).halfspace⟩⟩

theorem all_scales (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∃ u ∈ body F C x, ∀ r ∈ Ioc (0:ℝ) R, ∃ k ∈ Icc (1:ℝ) C,
        ∀ y ∈ closedBall x r, ∃ v ∈ body F C y, link C x y u v ∧ ‖v-u-k • (y-x)‖ ≤ ε*r := by
  obtain ⟨C,hC,R,hR,h⟩ := all_scales_affine hF hz hn hε
  refine ⟨C,hC,R,hR,fun x hx => ?_⟩
  obtain ⟨u,hu,hf⟩ := h x hx
  refine ⟨u,hu,fun r hr => ?_⟩
  obtain ⟨k,hk,ht⟩ := hf r hr
  exact ⟨k,hk,fun y hy => (ht y hy).1⟩

end UniqueCFT.Rigidity.Velocity.Ball
end
