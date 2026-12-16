module

public import UniqueCFT.Geometry.Pulse.FlatCoordinate
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A strict affine graph is the image of the horizontal plane under
one longitudinal boost, one null rotation and one null translation.
The covariance proof uses only these three ordinary motions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Flat

open Set Wedge

def dilation (s : ℝ) (hs : 0 < s) : Point ≃ₜ Point where
  toFun := boost s
  invFun := boost s⁻¹
  left_inv := boost_inv hs
  right_inv p := by simpa only [inv_inv] using boost_inv (inv_pos.mpr hs) p
  continuous_toFun := continuous_boost _
  continuous_invFun := continuous_boost _

def nullFrame (b c : ℝ) : Point ≃ₜ Point where
  toFun := nullMove 0 b c
  invFun := nullMove 0 (-b) (-c)
  left_inv p := by rw [nullMove_comp]; simp [nullMove]
  right_inv p := by rw [nullMove_comp]; simp [nullMove]
  continuous_toFun := by unfold nullMove; fun_prop
  continuous_invFun := by unfold nullMove; fun_prop

variable (a : Flat) (ha : ‖a.linear‖ < 1)

def frame (ha : ‖a.linear‖ < 1) : Point ≃ₜ Point :=
  (dilation a.rapidityScale (a.scale_pos ha)).trans (nullFrame a.shear a.level)

theorem frame_apply (p : Point) :
    a.frame ha p = nullMove 0 a.shear a.level (boost a.rapidityScale p) := rfl

theorem frame_spacelike (p q : Point) :
    spacelike (a.frame ha p) (a.frame ha q) ↔ spacelike p q := by
  rw [frame_apply, frame_apply, nullMove_spacelike]
  have hp := a.scale_pos ha
  simp only [boost, spacelike]
  rw [← sub_div, ← mul_sub, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

private theorem plane_condition (p : Point) : p ∈ range plane ↔ p.2.2 = p.1 := by
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  intro h
  exact ⟨⟨p.2.1, p.1⟩, Prod.ext rfl (Prod.ext rfl h.symm)⟩

theorem frame_mem_graph (p : Point) : a.frame ha p ∈ a.graph ↔ p ∈ range plane := by
  have hp := a.scale_pos ha
  rw [a.graph_iff ha, a.frame_apply, plane_condition]
  simp only [nullMove, boost, add_zero]
  have he : a.slope * (p.1 / a.rapidityScale) +
        2 * a.shear * (p.2.1 - a.shear * (p.1 / a.rapidityScale)) + a.level =
      a.rapidityScale * p.1 + 2 * a.shear * p.2.1 -
        a.shear ^ 2 * (p.1 / a.rapidityScale) + a.level := by
    rw [a.slope_eq ha]
    field_simp
    ring
  rw [he, add_left_inj, sub_left_inj, add_left_inj]
  exact mul_right_inj' hp.ne'

theorem frame_graph : a.frame ha '' range plane = a.graph := by
  ext p
  obtain ⟨q, rfl⟩ := (a.frame ha).surjective p
  rw [a.frame_mem_graph]
  exact ⟨fun ⟨x, hx, he⟩ => (a.frame ha).injective he ▸ hx, fun h => ⟨q, h, rfl⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def motion (S : Wedge.System H) : Motion H :=
  S.weyl.vertical a.level * (S.weyl.op 0 a.shear * S.modular.boost (S.net.cut 0) a.rapidityScale)

theorem covariant (S : Wedge.System H) (U : Set Point) (hu : IsOpen U) :
    S.net.alg (a.frame ha '' U) = conjugate (a.motion S) (S.net.alg U) := by
  have hs := a.scale_pos ha
  have hb : IsOpen (boost a.rapidityScale '' U) :=
    (dilation _ hs).isOpenMap U hu
  have hw : IsOpen (weylMove 0 a.shear '' (boost a.rapidityScale '' U)) := by
    rw [weylMove, zero_mul]
    exact (nullFrame _ 0).isOpenMap _ hb
  rw [motion, conjugate_mul, conjugate_mul, S.boost_image _ hs _ hu,
    S.weyl_image _ _ _ hb, S.vertical_image _ _ hw, image_image, image_image]
  apply congrArg S.net.alg
  apply congrArg (fun f : Point → Point => f '' U)
  funext p
  simp only [frame_apply, weylMove, nullMove_comp, zero_add, zero_mul, mul_zero, add_zero]

end UniqueCFT.Geometry.Pulse.Flat
end
