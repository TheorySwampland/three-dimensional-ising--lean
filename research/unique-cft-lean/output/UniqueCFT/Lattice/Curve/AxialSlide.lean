module

public import UniqueCFT.Lattice.Curve.AxialTube
public import UniqueCFT.Lattice.Narrow.RelativeCone
public import UniqueCFT.Lattice.Planar.Mixed.Contract
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Sliding toward the far cap of a sufficiently thin axial tube.
Every point in the closure of the tube moves strictly inside. Near
the root disk, the displacement lies in either prescribed cone,
depending on the direction of travel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.axialTube

open Set Metric Entropy.Planar.MixedInset

variable {q e z : ℂ} {r R d κ s : ℝ} {U V : Set ℂ}

private theorem shrink_dist (q e z : ℂ) (r x : ℝ) (hs : 0 < s) :
    dist (shrink (q + r • e) s z) (q + (x+(1-s)*(r-x)) • e) =
      s * dist z (q+x • e) := by
  rw [dist_eq_norm,dist_eq_norm,shrink,
    show s • z - (s-1) • (q+r • e) - (q+(x+(1-s)*(r-x)) • e) = s • (z-(q+x • e)) by
      module,
    norm_smul,Real.norm_eq_abs,abs_of_pos hs]

private theorem slide_dist (q e z : ℂ) (r x : ℝ) (hs : s < 1) :
    dist (shrink (q + r • e) s z) (z + ((1-s)*(r-x)) • e) =
      (1-s) * dist z (q+x • e) := by
  rw [dist_eq_norm,dist_eq_norm,shrink,
    show s • z - (s-1) • (q+r • e) - (z+((1-s)*(r-x)) • e) = (1-s) • (q+x • e-z) by
      module,
    norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs),norm_sub_rev (q+x • e)]

theorem slide_relative {W : Set ℂ} (hu : RelativeCone U W q R κ e) (hv : RelativeCone V W q R κ (-e))
    (hq : q ∈ closure U) (hr : 0 < r) (hR : r ≤ R)
    (hd : 0 < d) (hd' : d ≤ r) (hk : d < κ * (r/2))
    (hs : s ∈ Ioo (0:ℝ) 1) (hz : z ∈ closure (axialTube q e r d)) :
    let y := shrink (q + r • e) s z
    y ∈ axialTube q e r d ∧
      (y ∈ interior (closure (U ∪ W)) ∨
      ((z ∈ closure U → y ∈ interior (closure (U ∪ W))) ∧
       (y ∈ closure V → z ∈ interior (closure (V ∪ W))))) := by
  let y := shrink (q + r • e) s z
  obtain ⟨x,hx,hzx⟩ := closed_bounds hz
  let a := (1-s)*(r-x)
  have hs' := sub_pos.mpr hs.2
  have ha : 0 ≤ a := mul_nonneg hs'.le (sub_nonneg.mpr hx.2)
  have hx' : x+a ≤ r := by
    have hh := mul_nonneg hs.1.le (sub_nonneg.mpr hx.2)
    unfold a
    linarith
  have hyx : dist y (q + (x+a) • e) < d := by
    rw [show y = shrink (q + r • e) s z from rfl, show a = (1-s)*(r-x) from rfl,shrink_dist _ _ _ _ _ hs.1]
    exact (mul_le_mul_of_nonneg_left hzx hs.1.le).trans_lt (mul_lt_of_lt_one_left hd hs.2)
  have hy : y ∈ axialTube q e r d := ⟨x+a,⟨add_nonneg hx.1 ha,hx'⟩,hyx⟩
  refine ⟨hy,?_⟩
  rcases le_or_gt (r/2) x with h|h
  · left
    have ht : x+a ∈ Ioo 0 (2*R) := ⟨by linarith,by linarith⟩
    have hh := hu.slide q ⟨hq,mem_ball_self (by linarith)⟩ _ ht
    apply interior_maximal hh isOpen_ball
    exact mem_ball.mpr (hyx.trans (hk.trans_le
      (mul_le_mul_of_nonneg_left (by linarith) hu.width.le)))
  have ht : a ∈ Ioo 0 (2*R) :=
    ⟨mul_pos hs' (by linarith),by linarith only [hx',hx.1,hr,hR]⟩
  have hh : dist y (z+a • e) < κ*a := by
    rw [show y = shrink (q + r • e) s z from rfl, show a = (1-s)*(r-x) from rfl,
      slide_dist _ _ _ _ _ hs.2,mul_left_comm κ]
    exact mul_lt_mul_of_pos_left
      (hzx.trans_lt (hk.trans_le (mul_le_mul_of_nonneg_left (by linarith) hu.width.le))) hs'
  have hi : closure (axialTube q e r d) ⊆ ball q (4*R) :=
    (closure_mono (subset hu.unit)).trans (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))
  right
  constructor
  · exact fun hz' => interior_maximal (hu.slide z ⟨hz',hi hz⟩ _ ht) isOpen_ball (mem_ball.mpr hh)
  · intro hy'
    apply interior_maximal (hv.slide y ⟨hy',hi (subset_closure hy)⟩ _ ht) isOpen_ball
    rw [mem_ball,dist_eq_norm,show z - (y + a • -e) = (z+a • e)-y by module,← dist_eq_norm,
      dist_comm]
    exact hh

theorem slide (hu : InwardCone U q R κ e) (hv : InwardCone V q R κ (-e))
    (hq : q ∈ closure U) (hr : 0 < r) (hR : r ≤ R)
    (hd : 0 < d) (hd' : d ≤ r) (hk : d < κ * (r/2))
    (hs : s ∈ Ioo (0:ℝ) 1) (hz : z ∈ closure (axialTube q e r d)) :
    let y := shrink (q + r • e) s z
    y ∈ axialTube q e r d ∧
      (y ∈ interior (closure U) ∨
      ((z ∈ closure U → y ∈ interior (closure U)) ∧
       (y ∈ closure V → z ∈ interior (closure V)))) := by
  simpa only [union_empty] using
    slide_relative (hu.relative ∅) (hv.relative ∅) hq hr hR hd hd' hk hs hz

end UniqueCFT.Narrow.axialTube
end
