module

public import UniqueCFT.Analysis.Rigidity.Velocity.RefineHelly
public import UniqueCFT.Analysis.Rigidity.Velocity.Fixed

/-! Nonempty simultaneous refinements on one common small ball.
The initial finite list has a size fixed by the dimension and the
requested depth; its velocity bound is independent of the points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Metric Set Filter Module
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ}

theorem together_body (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Together (closedBall 0 r) C (body F C) n := by
  obtain ⟨C,hC,he⟩ := fixed_points (ι := Fin n) hF hz hn
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨C,hC,r,hr,fun p hp => ?_⟩
  have hp' : p ∈ closedBall (0:Fin n → E) r := mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i => mem_closedBall_zero_iff.mp (hp i))
  obtain ⟨V,hV,hW⟩ := h hp'
  refine ⟨fun i => -V i,fun i => ?_,fun i j => ?_⟩
  · change -V i ∈ body F C (p i)
    rw [body,mem_ofPred_eq,norm_neg,inner_neg_right,map_neg]
    exact ⟨(hV i).1,le_neg.mpr (hV i).2.1,neg_nonneg.mpr (hV i).2.2⟩
  change link C (p i) (p j) (-V i) (-V j)
  rw [link,neg_sub_neg,← neg_sub (V j) (V i),inner_neg_right,norm_neg]
  exact ⟨le_neg.mpr (hW j i).1,(hW j i).2⟩

theorem refined_points (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (k n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ),
      Together (closedBall 0 r) C (refine (closedBall 0 r) C k (body F C)) n := by
  obtain ⟨C,hC,r,hr,h⟩ := together_body hF hz hn (order (finrank ℝ E) k n)
  exact ⟨C,hC,r,hr,h.refined k (nonempty_closedBall.mpr hr.le)
    (body_convex F C) (body_compact F C)⟩

theorem refine_body (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (k : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ x ∈ closedBall (0:E) r,
      (refine (closedBall 0 r) C k (body F C) x).Nonempty := by
  obtain ⟨C,hC,r,hr,h⟩ := refined_points hF hz hn k 1
  refine ⟨C,hC,r,hr,fun x hx => ?_⟩
  obtain ⟨V,hV⟩ := h (fun _ => x) (fun _ => hx)
  exact ⟨V 0,hV.1 0⟩

end UniqueCFT.Rigidity.Velocity
end
