module

public import UniqueCFT.Conformal.Cap.Rotate
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rotation of the centered cap and its time shift from a parabolic
wedge cut. The rotation convention is that of the physical GNS net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open UniqueCFT.Geometry Geometry.Wedge Geometry.Sector Geometry.RayCut
open Geometry.Pulse (time position)
open GNS.Spectrum Set
open scoped Real

variable {t : ℝ}

theorem timelike_iff (p : Point) :
    0 < depth 0 p ∧ 0 < height 0 p ↔ ‖position p‖ < time p := by
  have he : time p ^ 2 - ‖position p‖ ^ 2 = determinant p := by
    simp only [Complex.sq_norm,Complex.normSq_apply,time,position,determinant,depth]
    ring
  constructor
  · rintro ⟨hd,hh⟩
    have hΔ := determinant_pos hd hh
    have hv := lt_of_le_of_lt (div_nonneg (sq_nonneg _) hd.le) (sub_pos.mp hh)
    have ht : 0 < time p := by unfold time; unfold depth at hd; linarith
    exact lt_of_pow_lt_pow_left₀ 2 ht.le (by linarith only [hΔ,he])
  intro h
  have hd : 0 < depth 0 p := by
    have hi := (Complex.im_le_norm (position p)).trans_lt h
    simp only [time,position,depth] at hi ⊢
    linarith
  refine ⟨hd,sub_pos.mpr ((div_lt_iff₀ hd).mpr ?_)⟩
  have hl := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  unfold determinant at he
  linarith only [he,hl]

theorem cap_rotate (t θ : ℝ) : rotate θ '' cap t 0 = cap t θ := by
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [rotate_mem_image_iff]
  simp only [cap,mem_ofPred_eq,← and_assoc,timelike_iff,projection_zero,projection_rotate]
  rw [rotate,SpatialRotation.time_turn,SpatialRotation.position_turn,LinearIsometryEquiv.norm_map]

theorem cap_wedge (t θ : ℝ) : cap t θ ⊆ wedge t 0 θ := by
  intro p hp
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [← cap_rotate,rotate_mem_image_iff] at hp
  rw [← wedge_rotate,wedge_zero,rotate_mem_image_iff]
  have hv := lt_of_le_of_lt (div_nonneg (sq_nonneg _) hp.1.le) (sub_pos.mp hp.2.1)
  exact ⟨neg_lt.mp ((projection_zero q).symm.trans_lt hp.2.2),hv⟩

theorem rotate_time_shift (t θ : ℝ) (p : Point) :
    rotate θ (p + (t,0,-t)) = rotate θ p + (t,0,-t) := by
  have ht : time (p + (t,0,-t)) = time p - t := by simp [time]; ring
  have hx : position (p + (t,0,-t)) = position p := by
    apply Complex.ext <;> simp [position]; ring
  rw [rotate,SpatialRotation.coordinates,SpatialRotation.coordinates,ht,hx]
  ext <;> simp [ofSpaceTime] <;> ring

theorem reflect_rotate (θ : ℝ) (p : Point) :
    reflect (rotate θ p) = rotate (-θ) (reflect p) := by
  rw [rotate,rotate,SpatialRotation.coordinates,SpatialRotation.coordinates]
  ext <;> simp only [ofSpaceTime,reflect,position,time,rotation_apply,Circle.coe_exp,
    Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Real.cos_neg,Real.sin_neg] <;> ring

theorem cut_zero (ht : 0 < t) :
    shifted (t,0,-t) (region (const (-t) + quad t⁻¹)) = cap t 0 := by
  have he : const (-t) + quad t⁻¹ = parabola t⁻¹ 0 (-t) := by
    funext x
    simp [const,parabola,quad]
  rw [he,region_parabola (inv_pos.mpr ht),inv_inv]
  ext p
  simp only [shifted,future,cap,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,add_zero,
    sub_zero,projection_zero,height,depth]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have hd : 0 < 0-p.1 := by linarith only [h₂]
    refine ⟨hd,sub_pos.mpr ((div_lt_iff₀ hd).mpr ?_),by linarith only [h₁]⟩
    linarith only [h₃]
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith only [h₃],by linarith only [h₁],
      by linarith only [(div_lt_iff₀ h₁).mp (sub_pos.mp h₂)]⟩

end UniqueCFT.Cap
end
