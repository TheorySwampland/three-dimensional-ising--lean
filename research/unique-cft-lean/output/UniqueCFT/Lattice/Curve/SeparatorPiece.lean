module

public import UniqueCFT.Lattice.Curve.SeparatorStone
public import UniqueCFT.Lattice.Curve.GuardArm
import Mathlib.Tactic.Linarith

/-! Each terminal piece is contained in a straight arm. The
orientation of the two arms may be exchanged at any one crossing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

theorem pad_arms (hr : 0 < r) (hz : z ∈ S.pad r b i) :
    ((S.q i z).re < 0 → z ∈ frame (S.θ i) (S.centerShift r i) ⁻¹' leftArm r (3*r)) ∧
    (0 < (S.q i z).re → z ∈ frame (S.θ i) (S.centerShift r i) ⁻¹' rightArm r (3*r)) := by
  obtain ⟨_,hx,hy,hy',hn⟩ := hz
  rw [S.abs_x] at hx
  simp only [mem_preimage,S.frame_eq]
  exact guard_arm hr hx.le hy hy' hn

theorem terminal {allowed : ℝ → Prop} (S : Separator P B U V)
    (hr : 0 < r) (ha : allowed r) (i : Fin S.count) :
    Bridge allowed 1 ∅ (S.stone r i) (S.pad r false i) (S.pad r true i) := by
  cases h : S.side i
  · refine .terminal _ _ hr ha (S.stone_frame r i) ?_ ?_
    · intro z hz
      exact (pad_arms hr hz).1 (by simpa [x,h,orient,orientSide] using hz.1)
    intro z hz
    exact (pad_arms hr hz).2 (by simpa [x,h,orient,orientSide] using hz.1)
  refine .swap (.terminal _ _ hr ha (S.stone_frame r i) ?_ ?_)
  · intro z hz
    exact (pad_arms hr hz).1 (by simpa [x,h,orient,orientSide] using hz.1)
  intro z hz
  exact (pad_arms hr hz).2 (by simpa [x,h,orient,orientSide] using hz.1)

theorem stone_bounds (hr : 0 < r) (hz : z ∈ closure (S.stone r i)) :
    dist z (S.p i) ≤ 2*r ∧ |S.x i z| ≤ r := by
  have hn : ‖S.q i z + (r:ℂ)*Complex.I‖ ≤ r :=
    closure_minimal (t := {w | ‖S.q i w + (r:ℂ)*Complex.I‖ ≤ r}) (fun w h => (show ‖S.q i w + (r:ℂ)*Complex.I‖ < r from h).le)
      (isClosed_le ((S.continuous_q i).add continuous_const).norm continuous_const) hz
  constructor
  · rw [← S.norm_q]
    have h := norm_sub_le (S.q i z + (r:ℂ)*Complex.I) ((r:ℂ)*Complex.I)
    rw [add_sub_cancel_right,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg hr.le] at h
    linarith only [h,hn]
  rw [S.abs_x]
  simpa only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using
    (Complex.abs_re_le_norm _).trans hn

theorem pad_bounds (hz : z ∈ S.pad r b i) : dist z (S.p i) < 4*r := by
  obtain ⟨_,hx,hy,hy',_⟩ := hz
  rw [S.abs_x] at hx
  rw [← S.norm_q]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [abs_of_neg hy']
  linarith only [hx,hy]

theorem block_bounds (hr : 0 < r) (hz : z ∈ S.block r i) : dist z (S.p i) < 4*r := by
  rcases hz with (h | h) | h
  · exact pad_bounds h
  · exact (stone_bounds hr (subset_closure h)).1.trans_lt (by linarith only [hr])
  exact pad_bounds h

namespace Scale

variable (g : S.Scale r)
include g

theorem stone_mem (hz : z ∈ S.stone r i) : z ∈ B :=
  (S.mem_local i z).mp ((g.guard i).disk hz).1

theorem stone_subset : S.allStones r ⊆ B := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact g.stone_mem hi

theorem common (hi : dist z (S.p i) ≤ 5*r) (hj : dist z (S.p j) ≤ 5*r) : i = j := by
  by_contra hn
  linarith only [dist_triangle (S.p i) z (S.p j),dist_comm z (S.p i),hi,hj,g.gap _ _ hn]

theorem pads_disjoint : Disjoint (S.allPads r false) (S.allPads r true) := by
  refine disjoint_left.mpr fun z hz hw => ?_
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  have he : i = j := g.common (by linarith only [pad_bounds hi,g.pos])
    (by linarith only [pad_bounds hj,g.pos])
  subst j
  exact (show 0 < S.x i z from hi.1).not_ge (neg_pos.mp (show 0 < - S.x i z from hj.1)).le

end Scale

end UniqueCFT.Entropy.Sweep.Curve.Separator
end
