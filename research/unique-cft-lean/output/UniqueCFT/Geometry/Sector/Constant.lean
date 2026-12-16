module

public import UniqueCFT.Geometry.Sector.Tilt
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The constant inverse radius gives an ordinary truncated light cone
with a translated parabolic wedge at its upper rim. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open scoped Topology

variable {c a b : ℝ} {p q : Point} {F : Profile}

theorem mem_cone_const (hc : 0 < c) {p : Point} :
    p ∈ cone (const c) ↔ 0 < depth 0 p ∧ 0 < height 0 p ∧ depth 0 p < c⁻¹ := by
  have he : Cone.tilted 0 c⁻¹ 0 = const c := by
    funext y
    simp only [Cone.tilted,const,Real.cos_zero,Real.sin_zero,add_zero,sub_zero,mul_one,
      mul_zero,zero_div,zero_mul,sub_self]
    field_simp
    ring
  have hp : projection 0 p = depth 0 p := by
    rw [projection,Real.cos_zero,Real.sin_zero]
    ring
  rw [← he,tilted_zero (inv_pos.mpr hc)]
  simp only [cap,mem_ofPred_eq,hp]

theorem cone_const (hc : 0 < c) :
    cone (const c) = shifted (c⁻¹,0,0) (region (quad c)) := by
  have hr : region (quad c) = future (c⁻¹,0,0) := region_parabola hc 0 0
  rw [hr]
  ext p
  rw [mem_cone_const hc]
  simp only [shifted,future,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,add_zero,sub_zero,
    height,depth]
  constructor
  · rintro ⟨hd,hh,he⟩
    refine ⟨by linarith only [he],by linarith only [hd],?_⟩
    rw [show c⁻¹-(p.1+c⁻¹)=0-p.1 by ring]
    exact (div_lt_iff₀ hd).mp (sub_pos.mp hh)
  · rintro ⟨he,hd,hh⟩
    have h : 0 < 0 - p.1 := by linarith only [hd]
    refine ⟨h,sub_pos.mpr ((div_lt_iff₀ h).mpr ?_),by linarith only [he]⟩
    rwa [show 0-p.1=c⁻¹-(p.1+c⁻¹) by ring]

theorem sector_const (hc : 0 < c) (b : ℝ) :
    sector (const c) b = tube 0 c⁻¹ b := by
  ext p
  simp only [sector,mem_inter_iff,mem_cone_const hc,mem_ofPred_eq,tube]
  tauto

theorem shifted_tube (a b : ℝ) : shifted (a,0,0) (tube a a b) = tube 0 a b := by
  ext p
  simpa only [zero_add,shifted,mem_ofPred_eq] using
    (translate_mem a (r := 0) (a := a) (b := b) (p := p))

end UniqueCFT.Geometry.Sector
end
