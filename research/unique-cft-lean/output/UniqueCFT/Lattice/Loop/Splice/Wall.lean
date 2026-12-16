module

public import UniqueCFT.Lattice.Loop.Splice.Select
public import UniqueCFT.Lattice.Curve.Flex
import Mathlib.Tactic.Linarith

/-! The distant portions of two wings may be enlarged independently.
Inside the transverse collar they still fit the original aperture.
The disk, its hole and both terminal disks remain fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve

structure Wall (g : Bend) (r b L ρ δ : ℝ) where
  base : Aperture g r b (2*L) ρ δ
  U : Set ℂ
  V : Set ℂ
  windows : Windows (ball 0 r) U V
  left_curve : CurveCover (frontier U)
  right_curve : CurveCover (frontier V)
  inlet : ∀ z ∈ U, 0 < line r z
  outlet : ∀ z ∈ V, line r z < 0
  bound : ∀ z ∈ U ∪ V, ‖z‖ ≤ 2*L
  locality : ∀ z ∈ U ∪ V, |line r z| ≤ 2*ρ → z ∈ head g r b ∪ tail g r b (2*L)

namespace Wall

variable {g : Bend} {r b L ρ δ : ℝ} (w : Wall g r b L ρ δ) {z : ℂ} {i : Bool}

def rail : LineCut := {w.base.plan with U := w.U, V := w.V}

theorem joint_eq : w.rail.joint = pair r ρ := w.base.joint_eq

theorem local_support (hz : z ∈ w.rail.support) (hx : |line r z| ≤ 2*ρ) :
    z ∈ w.base.plan.support := hz.imp_left fun hu => w.locality z hu hx

theorem support_bound (hz : z ∈ w.rail.support) :
    ‖z‖ + 2*w.rail.δ ≤ w.rail.R := by
  rcases hz with hu|hb
  · exact add_le_add_left (w.bound _ hu) _
  exact w.base.support_bound (Or.inr hb)

theorem hole_deep :
    w.rail.gate.separated w.rail.hole (w.rail.U ∪ w.rail.B)ᶜ := by
  left
  intro z hz _
  have hm : ‖z‖ ≤ r-ρ := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  change ‖z‖ ≤ 2*L+2*δ ∧ _
  refine ⟨by linarith only [hm,w.base.outer,w.base.reserve.pos,w.base.radius,w.base.positive],?_⟩
  intro y hy _
  have hn : r ≤ dist y 0 := le_of_not_gt fun h₀ => hy (Or.inr h₀)
  have ht := dist_triangle y z 0
  rw [dist_comm y z,dist_zero_right (a := z)] at ht
  change δ ≤ dist z y
  linarith only [hn,ht,hm,w.base.thin,w.base.positive]

theorem local_band (hz : z ∈ w.rail.wing i) (hl : w.rail.coord i z ≤ 7*ρ/4) :
    ∃ j, orient i (cross j z) = w.rail.coord i z ∧ |along j z - (r-ρ)| < ρ ∧
      (ρ ≤ w.rail.coord i z → |along j z - (r-ρ)| < ρ-2*δ) := by
  have he : w.rail.coord i z = |line r z| :=
    (abs_of_pos hz.2.2).symm.trans (abs_orient _ _)
  have hx : |line r z| ≤ 2*ρ := by linarith only [he,hl,w.base.radius]
  have hh := w.local_support hz.1 hx
  obtain ⟨j,hj,hy,hu⟩ := w.base.strip_at (w.base.member hh) (w.base.support_lower hh hz.2.1) hx
  exact ⟨j,by rw [hj]; rfl,hy,by rwa [he]⟩

end Wall
end UniqueCFT.Entropy.Sweep.Splice
end
