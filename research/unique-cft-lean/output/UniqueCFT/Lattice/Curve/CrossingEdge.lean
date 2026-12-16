module

public import UniqueCFT.Lattice.Curve.CrossingWall
public import UniqueCFT.Lattice.Curve.RelativeData
import Mathlib.Tactic.Linarith

/-! The far ends of a transverse rectangle lie strictly on opposite
sides of the interface. Its remaining two edges each meet the free
interface in at most one point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.CrossingScale

open Set Metric Narrow Planar Geometry.Kelvin

variable {U W V : Set ℂ} {l κ b K ρ : ℝ} {q z e : ℂ}
    (g : CrossingScale l κ b K ρ) (h : RelativeData U W V q e l κ b K ρ)

def crossings (U V : Set ℂ) (q e : ℂ) :=
  {z ∈ closure U ∩ closure V | g.wall q e z = 0}

include h

theorem axial_strict (hz : z ∈ g.crossings U V q e) : |dot e (z-q)| < g.a := by
  have hh := g.wall_bounds hz.2.ge
  have ht : g.a ∈ Ioo 0 (2*l) := ⟨g.length,by linarith only [g.inner,g.length]⟩
  have hd := chart_dist h.into.unit q z
  apply lt_of_le_of_ne hh.1
  intro he
  rcases le_total 0 (dot e (z-q)) with hs|hs
  · rw [abs_of_nonneg hs] at he
    rw [he] at hd
    have hc : q ∈ ball q (4*l) := mem_ball_self (by linarith [h.into.radius])
    have hu : z ∈ interior (closure (U ∪ W)) := by
      apply interior_maximal (h.into.slide q ⟨h.origin,hc⟩ g.a ht) isOpen_ball
      rw [mem_ball,hd]
      linarith only [hh.2,g.transverse,g.probe]
    exact disjoint_left.mp (PlanePartition.away_closure isOpen_interior
      (PlanePartition.fill_disjoint h.partition.right
        (disjoint_union_right.mpr ⟨h.partition.left_right.symm,h.partition.center_right.symm⟩)).symm)
      hu hz.1.2
  · rw [abs_of_nonpos hs] at he
    rw [show dot e (z-q) = -g.a by linarith only [he],neg_smul,← smul_neg] at hd
    obtain ⟨w,hw,hw'⟩ := h.near
    have hc : w ∈ ball q (4*l) := ball_subset_ball
      (by linarith only [g.inner,g.narrow,g.probe] : ρ ≤ 4*l) hw'
    have hv : z ∈ interior (closure (V ∪ W)) := by
      apply interior_maximal (h.away.slide w ⟨hw,hc⟩ g.a ht) isOpen_ball
      rw [mem_ball]
      apply (dist_triangle z (q + g.a • -e) (w + g.a • -e)).trans_lt
      rw [dist_add_right,dist_comm q w,hd]
      linarith only [mem_ball.mp hw',hh.2,g.transverse]
    exact disjoint_left.mp (PlanePartition.away_closure isOpen_interior
      (PlanePartition.fill_disjoint h.partition.left
        (disjoint_union_right.mpr ⟨h.partition.left_right,h.partition.left_center⟩)).symm)
      hv hz.1.1

theorem edge (hz : z ∈ g.crossings U V q e) : |lateral e (z-q)| = 2*ρ := by
  have hs := g.axial_strict h hz
  refine le_antisymm (g.wall_bounds hz.2.ge).2 (le_of_not_gt ?_)
  intro he
  have hh : 0 < g.wall q e z := (lt_min (sub_pos.mpr hs)
    (sub_pos.mpr he)).trans_le (le_max_right _ _)
  exact hh.ne hz.2.symm

theorem crossing_distance (hz : z ∈ g.crossings U V q e) :
    ρ < dist z q ∧ dist z q < 2*g.a := by
  refine ⟨?_,g.wall_near h.into.unit hz.2.ge⟩
  rw [dist_eq_norm]
  have he := lateral_bound h.into.unit (z-q)
  rw [g.edge h hz] at he
  linarith only [he,g.probe]

theorem crossing_normal (hz : z ∈ g.crossings U V q e) :
    z ∉ closure W ∧ ∃ n : ℂ, QuadraticAt U z n K ∧ b ≤ dot n (-e) := by
  have hd := g.crossing_distance h hz
  exact h.regular z hz.1 (mem_ball.mpr (hd.2.trans g.inner)) hd.1.le

theorem finite : (g.crossings U V q e).Finite := by
  have hm : MapsTo (fun z => lateral e (z-q)) (g.crossings U V q e)
      ({2*ρ,-(2*ρ)} : Set ℝ) := by
    intro z hz
    have he := g.edge h hz
    rcases le_total 0 (lateral e (z-q)) with hh|hh
    · rw [abs_of_nonneg hh] at he
      exact .inl he
    rw [abs_of_nonpos hh] at he
    exact .inr (show lateral e (z-q) = -(2*ρ) by linarith only [he])
  apply Finite.of_injOn hm _ (finite_insert.mpr (finite_singleton _))
  intro z hz w hw hzw
  exact axial_unique h.partition h.into hz.1 hw.1
    (mem_ball.mpr ((g.crossing_distance h hz).2.trans g.inner))
    (mem_ball.mpr ((g.crossing_distance h hw).2.trans g.inner)) hzw

end UniqueCFT.Entropy.Sweep.Curve.CrossingScale
end
