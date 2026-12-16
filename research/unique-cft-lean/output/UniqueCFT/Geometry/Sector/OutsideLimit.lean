module

public import UniqueCFT.Geometry.Sector.Outside
public import UniqueCFT.Geometry.Sector.Frame
public import UniqueCFT.Geometry.Sector.TiltLimit
public import UniqueCFT.Geometry.Sector.Constant
public import UniqueCFT.Geometry.Sector.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Removing the positive constant term after a change of frame.
The former vertical cutoff becomes the inequality at the separating
direction, hence is automatic for every interior point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Filter Set Wedge RayCut
open scoped Topology

variable {c d z ε : ℝ} {F G : Profile} {p : Point}

theorem frame_height_eq (z : ℝ) (hs : 0 < depth 0 p) (hw : 0 < height 0 p) :
    (height 0 (frame z p))⁻¹ = price p z := by
  have h := ((frame_positive z p).mpr ⟨hs,hw⟩).1
  have he : height 0 (frame z p) = determinant (frame z p) / depth 0 (frame z p) := by
    unfold height determinant
    field_simp
  rw [he,frame_determinant,inv_div,price_eq hs hw]
  congr 1
  simp only [quadratic,frame_apply,halfTurn,weylMove,nullMove,depth]
  ring

theorem FrameChange.height_lt (h : FrameChange z F G) (hd : 0 < d) (hz : F z = d)
    (hp : p ∈ cone G) : height 0 p < d⁻¹ := by
  rw [← h.image] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  have hw := ((frame_positive z q).mpr ⟨cone_depth hq,cone_height hq⟩).2
  rw [← inv_lt_inv₀ (inv_pos.mpr hd) hw, inv_inv, frame_height_eq z (cone_depth hq) (cone_height hq)]
  obtain ⟨δ,hδ,hq'⟩ := cone_scale_exhaust hq
  have he := cone_le hq' z
  rw [Pi.smul_apply,smul_eq_mul,hz] at he
  exact (lt_mul_of_one_lt_left hd (lt_add_of_pos_right _ hδ)).trans_le he

/-- Every interior point has a uniform positive margin in the inverse
radius inequality, valid in a whole neighborhood. -/
theorem cone_raise_exhaust (hp : p ∈ cone F) : ∃ ε : ℝ, 0 < ε ∧ p ∈ cone (fun y => ε + F y) := by
  obtain ⟨δ,hδ,hp'⟩ := cone_scale_exhaust hp
  have hs := cone_depth hp
  have hb : 0 < (depth 0 p)⁻¹/2 := half_pos (inv_pos.mpr hs)
  let b := (depth 0 p)⁻¹/2
  refine ⟨δ*b/(1+δ),div_pos (mul_pos hδ hb) (by positivity),?_⟩
  have hl : b < (depth 0 p)⁻¹ := half_lt_self (inv_pos.mpr hs)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_cone _).mem_nhds hp',
    (depth_continuous.continuousAt.inv₀ hs.ne').eventually (lt_mem_nhds hl)] with q hq hb'
  have hm (y : ℝ) : b ≤ price q y := le_trans (le_of_lt hb')
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (cone_height hq).le))
  refine ⟨cone_depth hq,cone_height hq,fun y => ?_⟩
  have hh := cone_le hq y
  rw [Pi.smul_apply,smul_eq_mul] at hh
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left (hm y) hδ.le]

namespace Outward

theorem change (hc : 0 < c) (z : ℝ) (hf : Continuous F)
    (hb : ∀ y, F y ∈ Icc c d) : FrameChange z F (reverse z F) :=
  ⟨hf,continuous_reverse hc z hf hb,fun _ _ => rfl⟩

theorem reverse_height (hc : 0 < c) (hf : Continuous F) (hb : ∀ y, F y ∈ Icc c d)
    (hz : F z = d) (hp : p ∈ cone (reverse z F)) : height 0 p < d⁻¹ :=
  (change hc z hf hb).height_lt (hc.trans_le (hb z).1 |>.trans_le (hb z).2) hz hp

theorem reverse_vertical (hc : 0 < c) (hb : ∀ y, F y ∈ Icc c d)
    (hp : p ∈ cone (reverse z F)) : p.2.2 < c⁻¹ := by
  have hh : reverse 0 (const c) ≤ reverse z F :=
    fun r => mul_le_mul_of_nonneg_left (hb _).1 (sq_nonneg r)
  have hq := cone_anti hh hp
  rw [← (change hc 0 (F := const c) (d := c) continuous_const (fun _ => ⟨le_rfl,le_rfl⟩)).image]
    at hq
  obtain ⟨q,hq,rfl⟩ := hq
  simpa only [frame_apply,halfTurn,weylMove,nullMove,depth,zero_sub] using
    ((mem_cone_const hc).mp hq).2.2

theorem raised_anti (z : ℝ) (F : Profile) : Monotone (fun ε => raised z ε F) :=
  fun _ _ h _ => add_le_add_left h _

theorem raised_subset (he : 0 ≤ ε) : sector (raised z ε F) d⁻¹ ⊆ cone (reverse z F) :=
  fun _ hp => cone_anti (show reverse z F ≤ raised z ε F from
    fun _ => le_add_of_nonneg_left he) hp.1

theorem raised_exhaust (hc : 0 < c) (hf : Continuous F) (hb : ∀ y, F y ∈ Icc c d)
    (hz : F z = d) (hp : p ∈ cone (reverse z F)) :
    ∃ ε : ℝ, 0 < ε ∧ p ∈ sector (raised z ε F) d⁻¹ := by
  obtain ⟨ε,he,hp'⟩ := cone_raise_exhaust hp
  exact ⟨ε,he,hp',reverse_height hc hf hb hz hp⟩

end Outward
end UniqueCFT.Geometry.Sector
end
