module

public import UniqueCFT.Lattice.Curve.ArmCover
public import UniqueCFT.Lattice.Narrow.Inward
import Mathlib.Tactic.Linarith

/-! A short straight tube along an inward direction, including the
two endpoint disks. Its outer contour is a rectifiable curve. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open Set Metric Entropy.Sweep Entropy.Sweep.Curve

def axialTube (q e : ℂ) (r d : ℝ) : Set ℂ :=
  {z | ∃ x ∈ Icc (0:ℝ) r, dist z (q + x • e) < d}

namespace axialTube

variable {q e z : ℂ} {r d : ℝ}

theorem open_set : IsOpen (axialTube q e r d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨x,hx,hz⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hz))
    (fun _ hw => ⟨x,hx,mem_ball.mp hw⟩)

theorem contains (hr : 0 ≤ r) : ball q d ⊆ axialTube q e r d := by
  intro z hz
  exact ⟨0,left_mem_Icc.mpr hr,by simpa only [zero_smul,add_zero] using mem_ball.mp hz⟩

theorem subset (he : ‖e‖ = 1) : axialTube q e r d ⊆ ball q (r+d) := by
  rintro z ⟨x,hx,hz⟩
  have h : dist (q + x • e) q = x := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg hx.1]
  rw [mem_ball]
  linarith only [dist_triangle z (q + x • e) q,h,hz,hx.2]

theorem bounded (q : ℂ) (he : ‖e‖ = 1) (r d : ℝ) :
    Bornology.IsBounded (axialTube q e r d) :=
  isBounded_ball.subset (subset he)

theorem cover (q : ℂ) (he : ‖e‖ = 1) (hr : 0 ≤ r) (d : ℝ) :
    CurveCover (frontier (axialTube q e r d)) := by
  let θ : Circle := ⟨e⁻¹,mem_sphere_zero_iff_norm.mpr (by rw [norm_inv,he,inv_one])⟩
  let v := rotation θ q
  have he' : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have hmap (x : ℝ) : frame θ v (q+x • e) = (x:ℂ) := by
    rw [frame,map_add,map_smul,show v = rotation θ q from rfl,add_sub_cancel_left,rotation_apply]
    change x • (e⁻¹ * e) = (x:ℂ)
    rw [inv_mul_cancel₀ he',Complex.real_smul,mul_one]
  have hh : axialTube q e r d = frame θ v ⁻¹' tube d 0 r := by
    ext z
    rw [mem_preimage,mem_tube_iff_exists hr]
    apply exists_congr
    intro x
    rw [← dist_eq_norm,← hmap x,(frame_isometry θ v).dist_eq]
  rw [hh]
  exact cover_frame _ _ (cover_tube _ hr)

theorem closed_bounds (hz : z ∈ closure (axialTube q e r d)) :
    ∃ x ∈ Icc (0:ℝ) r, dist z (q + x • e) ≤ d := by
  let f : ℝ × ℂ → ℂ := fun p => q + p.1 • e + p.2
  let K := Icc (0:ℝ) r ×ˢ closedBall (0:ℂ) d
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf : IsClosed (f '' K) := (hk.image (show Continuous f by unfold f; fun_prop)).isClosed
  have hi : axialTube q e r d ⊆ f '' K := by
    rintro w ⟨x,hx,hw⟩
    refine ⟨(x,w-(q+x • e)),⟨hx,mem_closedBall_zero_iff.mpr ?_⟩,?_⟩
    · rw [← dist_eq_norm]; exact hw.le
    · exact add_sub_cancel _ _
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ := closure_minimal hi hf hz
  exact ⟨x,hx,by simpa only [f,dist_eq_norm,add_sub_cancel_left] using
    (mem_closedBall_zero_iff.mp hy)⟩

end axialTube
end UniqueCFT.Narrow
end
