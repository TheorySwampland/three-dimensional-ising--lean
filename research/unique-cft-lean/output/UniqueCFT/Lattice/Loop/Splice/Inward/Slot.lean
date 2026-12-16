module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Location
public import UniqueCFT.Lattice.Narrow.Separator
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! The primary channel, with the external terminal disk removed.
Varying the thickness changes neither the center of the support disk
nor the direction of its auxiliary station. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor Curve Narrow

variable (p : Track) {ρ σ : ℝ} {z : ℂ}

def slotPad (ρ : ℝ) := p.place ⁻¹' ball (Complex.mk 0 (p.r-ρ)) ρ

def slotArea (ρ : ℝ) := closedBall (pole p.r) (p.r-ρ) \ p.slotPad ρ

theorem slot_pad (ρ : ℝ) : p.slotPad ρ =
    ball ((rotation p.axis).symm (rotation p.axis (pole p.r) + Complex.mk 0 (p.r-ρ))) ρ := by
  rw [← frame_disk]
  ext z
  simp only [slotPad,mem_preimage,mem_ball,dist_eq_norm,place,Curve.frame,
    map_sub,sub_zero,sub_add_eq_sub_sub]

theorem slot_eq : p.slotArea p.ρ = p.hole := by
  rw [slotArea,p.slot_pad,hole,pad,localFrame,frame_disk,offset]

theorem slot_closed (ρ : ℝ) : IsClosed (p.slotArea ρ) := by
  rw [slotArea,p.slot_pad]
  exact isClosed_closedBall.sdiff isOpen_ball

theorem slot_curve (ρ : ℝ) : CurveCover (frontier (p.slotArea ρ)) := by
  rw [slotArea,p.slot_pad]
  exact ((CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere).frontier_diff
    ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)

theorem slot_dist (ρ : ℝ) (z : ℂ) :
    dist (p.place z) (Complex.mk 0 (p.r-ρ))^2 =
      (p.place z).re^2 + ((p.place z).im-(p.r-ρ))^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [sub_zero,pow_two]

theorem slot_strict (hlt : ρ < σ) : closure (p.slotArea σ) ⊆ interior (p.slotArea ρ) := by
  rw [(p.slot_closed σ).closure_eq]
  let A := ball (pole p.r) (p.r-ρ) \
    p.place ⁻¹' closedBall (Complex.mk 0 (p.r-ρ)) ρ
  have ho : IsOpen A := isOpen_ball.sdiff (isClosed_closedBall.preimage p.place_isometry.continuous)
  have hi : A ⊆ p.slotArea ρ := sdiff_subset_sdiff ball_subset_closedBall
    (preimage_mono ball_subset_closedBall)
  refine Subset.trans ?_ (interior_maximal hi ho)
  intro z hz
  have hn : ‖p.place z‖ ≤ p.r-σ := by rw [p.place_norm]; exact mem_closedBall.mp hz.1
  have hm := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hn)
  refine ⟨mem_ball.mpr ((mem_closedBall.mp hz.1).trans_lt (by linarith only [hlt])),?_⟩
  intro hh
  have he : dist (p.place z) (Complex.mk 0 (p.r-σ)) ≤ dist (p.place z) (Complex.mk 0 (p.r-ρ)) := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg,p.slot_dist,p.slot_dist,
      sub_sq_comm (p.place z).im,sub_sq_comm (p.place z).im,add_le_add_iff_left]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hm) (by linarith only [hlt]) 2
  exact hz.2 (mem_ball.mpr ((he.trans (mem_closedBall.mp hh)).trans_lt hlt))

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
