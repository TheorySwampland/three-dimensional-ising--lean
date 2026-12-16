module

public import UniqueCFT.Entropy.Loop.Anchor.Joint
public import UniqueCFT.Entropy.TubeArea
import Mathlib.Tactic.Linarith

/-! The two fixed plates can be enlarged by tangent disks with radii
independent of the aperture. The swept strip stays disjoint from both
disks, including at the initial and final clocks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Metric

def filled (g : Bend) (ρ : ℝ) := g.plate ∪ ball (pole ρ) ρ

structure Reserve (g : Bend) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  le : ρ ≤ g.T/8

variable {g : Bend} {ρ r : ℝ} {z : ℂ}

theorem window_filled (g : Bend) (ρ : ℝ) : Window (g.filled ρ) :=
  g.window_plate.union (window_ball _ _)

theorem window_far (g : Bend) (ρ : ℝ) : Window (g.flip (g.filled ρ)) := by
  refine ⟨(g.window_filled ρ).measurable.preimage g.measurable_rev,?_⟩
  obtain ⟨R,hR⟩ := (g.window_filled ρ).bounded.exists_norm_le
  let p : ℂ := ⟨g.X,-g.Y⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨‖p‖+R,fun z hz => ?_⟩
  have hh := norm_sub_le p (p-z)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add le_rfl (hR _ hz))

theorem apart (g : Bend) (hu : 0 < g.T-r) (hz : dist z (pole r) < r) :
    g.T-r < dist (g.rev z) (pole (g.T-r)) := by
  rw [← g.local_dist] at hz
  rw [← g.second_dist,← sq_lt_sq₀ hu.le dist_nonneg]
  have hd := pole_dist (-g.localAt r z) (g.T-r)
  rw [Complex.neg_im,Complex.neg_re] at hd
  linarith only [hd,sq_nonneg (g.localAt r z).re,sq_nonneg (g.localAt r z).im,
    mul_neg_of_pos_of_neg hu (pole_below hz).2.2]

namespace Reserve

variable (h : g.Reserve ρ)
include h

theorem center (hr : g.T/8 ≤ r) (hz : z ∈ ball (pole ρ) ρ) : dist z (pole r) < r :=
  pole_mono h.pos hz (h.le.trans hr)

theorem front (hr : r ∈ g.interval) : g.filled ρ ⊆ g.front r := by
  rintro z (hz|hz)
  · exact g.plate_front hr hz
  have he := h.center hr.1.le hz
  rcases le_or_gt (g.pivot z) r with hp|hp
  · exact Or.inl ⟨hp,he⟩
  exact Or.inr ⟨hp,(g.apart (g.positive (g.opposite hr)) he).le⟩

theorem near : Disjoint g.active (g.filled ρ) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  have he := h.center hz.2.1 (hw.resolve_left (disjoint_left.mp g.active_plate hz))
  have hr : 0 < g.clock z := h.pos.trans_le (h.le.trans hz.2.1)
  have hu : 0 < g.T-g.clock z := by linarith only [hz.2.2,g.total]
  rcases le_total (g.pivot z) (g.clock z) with hp|hp
  · exact he.ne ((radiusAt_eq hz.1.2.2 hr).mp ((g.left hz.1 hp).2.mp rfl))
  exact (g.apart hu he).ne' ((radiusAt_eq (g.rev_core hz.1).2.2 hu).mp
    ((g.right hz.1 hp).2.mp rfl))

theorem far : Disjoint g.active (g.flip (g.filled ρ)) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  have hh : g.rev z ∈ g.active := by
    change z ∈ g.flip g.active
    rwa [g.flip_active]
  exact disjoint_left.mp h.near hh hw

theorem sides : Disjoint (g.filled ρ) (g.flip (g.filled ρ)) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  obtain ⟨r,hr,hp⟩ : ∃ r ∈ g.interval, g.pivot z ≠ r := by
    by_cases h : g.pivot z = g.T/2
    · exact ⟨g.T/3,⟨by linarith only [g.total],by linarith only [g.total]⟩,
        ne_of_lt (by linarith only [g.total,h]) |>.symm⟩
    exact ⟨g.T/2,⟨by linarith only [g.total],by linarith only [g.total]⟩,h⟩
  exact (g.front_rev hp).mp (h.front hr hz) (h.front (g.opposite hr) hw)

end Reserve
end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
