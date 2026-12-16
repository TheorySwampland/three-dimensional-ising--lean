module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallFiber
public import UniqueCFT.Analysis.Rigidity.Velocity.BallFinite
public import UniqueCFT.Analysis.Rigidity.Velocity.Sample
public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! One velocity and one positive scalar slope support an entire
closed ball. Each point retains its own exact velocity and its
Lipschitz and contraction bounds relative to the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter Metric
open scoped Topology RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε r : ℝ} {x y v w : E}

theorem Motion.positive (h : Motion F C x v) (hn : ∀ x, 0 ≤ F x) :
    -v ∈ body F C x := by
  rw [body,mem_ofPred_eq,norm_neg,inner_neg_right,map_neg]
  exact ⟨h.1,by linarith only [h.2.1],by linarith only [h.2.2,hn x]⟩

theorem Fitted.positive {b : E × ℝ} (h : Fitted F C ε r x y b) (hn : ∀ x, 0 ≤ F x) :
    ∃ v ∈ body F C y, link C x y (-b.1) v ∧
      ‖(v-(-b.1))-b.2 • (y-x)‖ ≤ ε*r := by
  obtain ⟨w,hw,hd,he⟩ := h
  refine ⟨-w,hw.positive hn,?_,?_⟩
  · rw [link,show -w - -b.1 = -(w-b.1) by abel,norm_neg,inner_neg_right]
    exact ⟨by linarith only [hd.2.1],hd.1⟩
  rw [show -w - -b.1 - b.2 • (y-x) = -(w-b.1+b.2 • (y-x)) by abel,norm_neg]
  exact he

abbrev Count (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ (E × ℝ) + 1)

variable [FiniteDimensional ℝ E]

theorem supported (hs : Simultaneous (Cloud E (Count E))) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ∃ b, Center F C z.1 b ∧ ∀ y ∈ closedBall z.1 z.2, Fitted F C ε z.2 z.1 y b := by
  obtain ⟨C,hC,h⟩ := finite_points hs hF hz hn hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hj hr
  let K (y : ↥(closedBall z.1 z.2)) := compatible F C ε z.2 z.1 y.val
  have hc (y) : Convex ℝ (K y) := compatible_convex _ _ _ _ _ _
  have hk (y) : IsCompact (K y) := compatible_compact _ _ _ _ _ _
  have ht (q : Count E → ↥(closedBall z.1 z.2)) : ∃ b, ∀ i, b ∈ K (q i) := by
    obtain ⟨b,hb,hg⟩ := hj hr (fun i => (q i).val) (fun i => (q i).property)
    exact ⟨b,fun i => ⟨hb,hg i⟩⟩
  obtain ⟨b,hb⟩ := helly_sample le_rfl hc hk ht
  exact ⟨b,(hb ⟨z.1,mem_closedBall_self hr.le⟩).1,fun y hy => (hb ⟨y,hy⟩).2⟩

theorem positive (hs : Simultaneous (Cloud E (Count E))) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ∃ u ∈ body F C z.1, ∃ k ∈ Icc (1:ℝ) C,
      ∀ y ∈ closedBall z.1 z.2, ∃ v ∈ body F C y,
        link C z.1 y u v ∧ ‖(v-u)-k • (y-z.1)‖ ≤ ε*z.2 := by
  obtain ⟨C,hC,h⟩ := supported hs hF hz hn hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hz hr
  obtain ⟨b,hb,hg⟩ := hz hr
  exact ⟨-b.1,hb.1.positive hn,b.2,hb.2,fun y hy => (hg y hy).positive hn⟩

end UniqueCFT.Rigidity.Velocity.Ball
end
