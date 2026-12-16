module

public import UniqueCFT.Geometry.Wedge.Net
public import UniqueCFT.Geometry.Wedge.Weyl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kinematic inputs for the profile argument

The fields are individual half-sided paths and covariance under ordinary
Poincaré motions. There is no covariance assumption for adding a
nonconstant profile to another nonflat cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

def const (s : ℝ) : Profile := fun _ => s

theorem Allowed.const (s : ℝ) : Allowed (Wedge.const s) :=
  bounded (k := s) (M := s) fun _ => ⟨le_rfl, le_rfl⟩

theorem region_const (s : ℝ) :
    region (const s) = {p | 0 < p.1 ∧ s < p.2.2} := by
  ext p
  constructor
  · intro h
    have k := lt_cover h p.2.1
    exact ⟨pos_of_mem h, by simpa [const, cover] using k⟩
  · rintro ⟨hq, hv⟩
    exact mem_region_of_bound (fun _ => le_refl s) hq hv

theorem flat_image (z d : ℝ) :
    nullMove z 0 d '' region 0 = region (const d) := by
  change nullMove z 0 d '' region (const 0) = _
  rw [region_const, region_const]
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1, by simpa [nullMove] using hp.2⟩
  · rintro p ⟨hq, hv⟩
    exact ⟨(p.1, p.2.1-z, p.2.2-d), ⟨hq, sub_pos.mpr hv⟩, by simp [nullMove]⟩

theorem quad_scale (a : ℝ) : a • quad 1 = quad a := by
  funext x
  simp [quad_apply]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A modular family of null cuts. The common operator data fix the
units and make the identifications between the cones explicit. -/
structure System (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  net : Net H
  modular : Modular H
  weyl : Weyl (Motion H)
  flow : Profile → Flow (Motion H)
  path : ∀ {f}, Allowed f → Path modular (net.cut 0) (net.cut f) (flow f)
  vacuum_weyl : ∀ a b, weyl.op a b modular.vacuum = modular.vacuum
  vacuum_vertical : ∀ c, weyl.vertical c modular.vacuum = modular.vacuum
  weyl_image : ∀ a b S, IsOpen S →
    conjugate (weyl.op a b) (net.alg S) = net.alg (weylMove a b '' S)
  vertical_image : ∀ c S, IsOpen S →
    conjugate (weyl.vertical c) (net.alg S) = net.alg (nullMove 0 0 c '' S)
  boost_image : ∀ r, 0 < r → ∀ S, IsOpen S →
    conjugate (modular.boost (net.cut 0) r) (net.alg S) = net.alg (boost r '' S)
  boost_weyl : ∀ r, 0 < r → ∀ a b, modular.boost (net.cut 0) r * weyl.op a b =
    weyl.op a (r*b) * modular.boost (net.cut 0) r
  boost_vertical : ∀ r, 0 < r → ∀ c, modular.boost (net.cut 0) r * weyl.vertical c =
    weyl.vertical (r*c) * modular.boost (net.cut 0) r

namespace System

variable (S : System H) {a : ℝ} {f : Profile}

def cone : Flow (Motion H) := S.flow (quad 1)

theorem dilate (ha : 0 < a) (f : Profile) :
    conjugate (S.modular.boost (S.net.cut 0) a) (S.net.cut f) = S.net.cut (a • f) := by
  change conjugate _ (S.net.alg (region f)) = _
  rw [S.boost_image _ ha _ (isOpen_region _), boost_region ha]
  rfl

theorem scale_path (ha : 0 < a) (hf : Allowed f) :
    Path S.modular (S.net.cut 0) (S.net.cut (a • f)) ((S.flow f).scale a) where
  fix t := (S.path hf).fix _
  move := by
    have he := S.dilate ha 0
    rw [smul_zero] at he
    change conjugate (S.flow f (a * 1)) _ = _
    rw [← S.dilate ha, ← (S.path hf).move, ← conjugate_mul,
      (S.path hf).scale _ ha, conjugate_mul, he]
  scale r hr t := by
    simp only [Flow.scale, (S.path hf).scale _ hr, mul_left_comm r a t]

theorem cone_path (ha : 0 < a) :
    Path S.modular (S.net.cut 0) (S.net.cut (quad a)) (S.cone.scale a) := by
  have he := S.scale_path ha (Allowed.parabolic one_pos 0 0)
  rw [show a • parabola 1 0 0 = quad a from quad_scale a] at he
  exact he

theorem cone_scale (ha : 0 < a) : S.flow (quad a) = S.cone.scale a :=
  (S.path (Allowed.parabolic ha 0 0)).unique (S.cone_path ha)

theorem flat_path (d : ℝ) :
    Path S.modular (S.net.cut 0) (S.net.cut (const d)) (S.weyl.vertical.scale d) where
  fix t := S.vacuum_vertical _
  move := by
    change conjugate (S.weyl.vertical (d*1)) (S.net.alg (region 0)) = _
    rw [mul_one, S.vertical_image _ _ (isOpen_region _), flat_image]
    rfl
  scale r hr t := by
    simp only [Flow.scale, S.boost_vertical _ hr, mul_left_comm r d t]

theorem horizontal (z : ℝ) :
    conjugate (S.weyl.op z 0) (S.net.cut 0) = S.net.cut 0 := by
  rw [Net.cut, S.weyl_image _ _ _ (isOpen_region _), weylMove, mul_zero, flat_image]
  rfl

theorem translate_cone (ha : 0 < a) (z d : ℝ) :
    conjugate (S.weyl.vertical d * S.weyl.op z 0) (S.net.cut (quad a)) =
      S.net.cut (parabola a z d) := by
  rw [conjugate_mul, Net.cut, S.weyl_image _ _ _ (isOpen_region _), weylMove,
    mul_zero, apex_image ha, S.vertical_image _ _ (isOpen_region _)]
  have he : nullMove 0 0 d '' region (parabola a z 0) = region (parabola a z d) := by
    rw [← apex_image ha, image_image, ← apex_image ha]
    congr 1
    funext p
    rw [nullMove_comp]
    simp
  rw [he]
  rfl

end System
end UniqueCFT.Geometry.Wedge
end
