module

public import UniqueCFT.Lattice.Report.Projection.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The magnetic support and the private-letter support stay near
the same physical point. In the last step, once the incoming radius
is at most one, the whole insertion involves at most one output. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {S : Finset Site} {c : Point 2} {r : ℝ} {z : Site}

def scale (n : ℕ) (c : Point 2) := (n:ℝ)⁻¹ • c

def Near (S : Finset Site) (c : Point 2) (r : ℝ) : Prop :=
  ∀ j ∈ S, dist (latticePoint 1 j) c ≤ 1+r

theorem distance_scale (n : ℕ) (x y : Point 2) :
    dist (scale n x) (scale n y) = dist x y / n := by
  rw [scale,scale,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm,inv_mul_eq_div]

theorem scale_point (n : ℕ) (j : Site) : scale n (latticePoint 1 j) =
    latticePoint (n:ℝ)⁻¹ j := by
  ext k
  simp [scale,latticePoint]

theorem touched_distance (hb : Buffer P D.slot n) (hs : Near S c r) (hz : z ∈ touched D S) :
    dist (latticePoint 1 z) (scale n c) ≤ P.menu.radius D.slot + r/n - 3/n := by
  obtain ⟨j,hj,hj'⟩ := (mem_touched D).mp hz
  apply (dist_triangle _ (scale n (latticePoint 1 j)) _).trans
  rw [distance_scale,scale_point,dist_comm]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr D.positive
  have hu := div_le_div_of_nonneg_right (hs j hj) hn.le
  rw [add_div] at hu
  linarith only [active_distance D hb hj',hu,show (1:ℝ)/n+3/n = 4/n by ring]

theorem Near.next (hb : Buffer P D.slot n) (hs : Near S c r) :
    Near (touched D S) (scale n c) (r/n) := by
  intro j hj
  linarith only [touched_distance D hb hs hj,P.radius_lt D.slot,
    show (0:ℝ) ≤ 3/n by positivity]

theorem joint_local (hb : Buffer P D.slot n) (hs : Near S c r) (j : Site)
    (hj : j ∈ joint D S) (x : Point 2)
    (hx : x ∈ Metric.ball (latticePoint 1 j) (P.menu.radius D.slot)) :
    dist (scale n x) (scale n c) < (2+r)/n ∨
      ∃ z ∈ touched D S, dist (scale n x) (latticePoint 1 z) < P.menu.radius D.slot := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr D.positive
  have hr := P.radius_lt D.slot
  rcases Finset.mem_union.mp hj with h|h
  · left
    rw [distance_scale]
    apply div_lt_div_of_pos_right _ hn
    exact (dist_triangle _ (latticePoint 1 j) _).trans_lt
      (by linarith only [Metric.mem_ball.mp hx,hs j h,hr])
  obtain ⟨i,hi,hj'⟩ := Finset.mem_biUnion.mp h
  right
  refine ⟨i,hi,(dist_triangle _ (scale n (latticePoint 1 j)) _).trans_lt ?_⟩
  rw [distance_scale,scale_point]
  have ht := div_lt_div_of_pos_right
    ((Metric.mem_ball.mp hx).trans (hr.trans (by norm_num : (1:ℝ)/2 < 4))) hn
  linarith only [ht,active_distance D hb hj']

variable (u : Space P.menu.A) {Δ : ℝ} {K : Kernel P.menu.A}
    {F : Probe P.menu.A} (h : Fixed P D.slot μ n D.positive Δ K)

include h in
theorem probe_transfer (hb : Buffer P D.slot n) (hs : Near S c r)
    (hf : Supported (Metric.ball c (2+r)) S F) {V : Set (Point 2)}
    (hv : Metric.ball (scale n c) ((2+r)/n) ⊆ V)
    (ht : ∀ z ∈ touched D S, Metric.ball (latticePoint 1 z) (P.menu.radius D.slot) ⊆ V) :
    Supported V (touched D S) (nextProbe D u K Δ S F) := by
  refine nextProbe_supported D u h hf ?_ ?_ ht
  · intro x hx
    apply hv
    exact Metric.mem_ball.mpr ((distance_scale n x c).trans_lt
      (div_lt_div_of_pos_right (Metric.mem_ball.mp hx) (Nat.cast_pos.mpr D.positive)))
  intro j hj x hx
  rcases joint_local D hb hs j hj x hx with he|⟨z,hz,hz'⟩
  · exact hv (Metric.mem_ball.mpr he)
  exact ht z hz (Metric.mem_ball.mpr hz')

include h in
theorem probe_next (hb : Buffer P D.slot n) (hs : Near S c r)
    (hf : Supported (Metric.ball c (2+r)) S F) :
    Supported (Metric.ball (scale n c) (2+r/n)) (touched D S) (nextProbe D u K Δ S F) := by
  refine probe_transfer D u h hb hs hf (Metric.ball_subset_ball ?_) ?_
  · rw [add_div]
    exact add_le_add_left (div_le_self (by norm_num) (Nat.one_le_cast.mpr D.positive)) _
  intro j hj x hx
  apply Metric.mem_ball.mpr
  exact (dist_triangle _ (latticePoint 1 j) _).trans_lt
    (by linarith only [Metric.mem_ball.mp hx,Near.next D hb hs j hj,P.radius_lt D.slot])

end UniqueCFT.Report.Projection
end
