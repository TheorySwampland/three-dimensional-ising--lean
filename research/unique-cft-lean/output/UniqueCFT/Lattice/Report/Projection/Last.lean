module

public import UniqueCFT.Lattice.Report.Projection.Position
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The final step places the surviving magnetic support in the
allowed instrument domain. A letter at any other cell cannot be
used in that reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_eq_zero)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {S : Finset Site} {c : Point 2} {r : ℝ} {z : Site}

private theorem point_eq {i j : Site}
    (h : dist (latticePoint 1 i) (latticePoint 1 j) < 1) : i = j := by
  rw [dist_eq_norm] at h
  funext k
  have hk := (norm_le_pi_norm (latticePoint 1 i - latticePoint 1 j) k).trans_lt h
  simp only [Pi.sub_apply,latticePoint,one_mul,Real.norm_eq_abs] at hk
  have he : |i k - j k| < (1:ℤ) := by exact_mod_cast hk
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  omega

theorem final_distance (hb : Buffer P D.slot n) (hs : Near S c r) (hr : r ≤ 1/2)
    (hz : z ∈ touched D S) :
    dist (latticePoint 1 z) (scale n c) + (2+r)/n ≤ P.menu.radius D.slot := by
  have hu := div_le_div_of_nonneg_right
    (show r+(2+r) ≤ 3 by linarith only [hr]) (Nat.cast_nonneg (α := ℝ) n)
  rw [add_div r] at hu
  linarith only [hu,touched_distance D hb hs hz]

theorem touched_single (hb : Buffer P D.slot n) (hs : Near S c r) (hr₀ : 0 ≤ r)
    (hr : r ≤ 1/2) (hz : z ∈ touched D S) : touched D S = {z} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hz,fun j hj => point_eq ?_⟩
  refine (dist_triangle _ (scale n c) _).trans_lt ?_
  rw [dist_comm _ (latticePoint 1 z)]
  linarith only [final_distance D hb hs hr hz,final_distance D hb hs hr hj,
    show 0 ≤ (2+r)/n by positivity,P.radius_lt D.slot]

variable (u : Space P.menu.A) {Δ : ℝ} {K : Kernel P.menu.A}
    {F : Probe P.menu.A} (h : Fixed P D.slot μ n D.positive Δ K)

include h in
theorem probe_last (hb : Buffer P D.slot n) (hs : Near S c r) (hr₀ : 0 ≤ r)
    (hr : r ≤ 1/2) (hf : Supported (Metric.ball c (2+r)) S F) (hz : z ∈ touched D S) :
    Supported (Metric.ball (latticePoint 1 z) (P.menu.radius D.slot))
      {z} (nextProbe D u K Δ S F) := by
  rw [← touched_single D hb hs hr₀ hr hz]
  refine probe_transfer D u h hb hs hf ?_ ?_
  · intro x hx
    apply Metric.mem_ball.mpr
    apply (dist_triangle _ (scale n c) _).trans_lt
    rw [dist_comm _ (latticePoint 1 z)]
    linarith only [Metric.mem_ball.mp hx,final_distance D hb hs hr hz]
  intro j hj
  rw [touched_single D hb hs hr₀ hr hz] at hj
  rw [Finset.mem_singleton.mp hj]

end UniqueCFT.Report.Projection
end
