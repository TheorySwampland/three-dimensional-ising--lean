module

public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The shear from the geometric stabilizer

The apex law uses only the vacuum-preserving null rotations about a
cone apex. The Weyl calculation then gives a common normal form for
all positive parabolic flows.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge.System

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : System H)

theorem cone_vertical (s t : ℝ) : Commute (S.cone s) (S.weyl.vertical t) := by
  have h : conjugate (S.weyl.vertical.scale 1 1) (S.net.cut (quad 1)) =
      S.net.cut (parabola 1 0 1) := by
    simpa only [Flow.scale, one_mul, Weyl.zero, mul_one] using
      S.translate_cone one_pos 0 1
  have he := (S.flat_path 1).commute (S.path (Allowed.parabolic one_pos 0 0))
    (S.path (Allowed.parabolic one_pos 0 1)) h t s
  simpa only [Flow.scale, one_mul, cone, quad] using he.symm

theorem pivot_fixed {R : ℝ} (hR : 0 < R) (η : ℝ) :
    conjugate (S.weyl.op (R*η) η) (S.net.cut (quad R⁻¹)) = S.net.cut (quad R⁻¹) := by
  rw [Net.cut, S.weyl_image _ _ _ (isOpen_region _), pivot_image hR]

theorem apex_law : S.weyl.ApexLaw S.cone where
  central := S.cone_vertical
  pivot τ R hR ht η := by
    let U := S.weyl.op (R*η) η
    let M := S.net.cut (quad R⁻¹)
    let t := 1-τ*R
    have he : S.modular.boost M t * U = U * S.modular.boost M t := by
      have h := S.modular.covariant M U (S.vacuum_weyl _ _) t ht
      rw [show conjugate U M = M from S.pivot_fixed hR _] at h
      exact (congrArg (· * U) h).trans (by rw [mul_assoc, inv_mul_cancel, mul_one])
    have hv : (R⁻¹ * (1-t)) = τ := by
      unfold t
      field_simp
      ring
    have ha : S.modular.boost M t = S.cone τ * S.modular.boost (S.net.cut 0) t := by
      rw [← hv]
      exact (S.cone_path (inv_pos.mpr hR)).ratio ht
    unfold U at he
    rw [ha, mul_assoc, S.boost_weyl _ ht, ← mul_assoc, ← mul_assoc] at he
    unfold Weyl.ShearAt
    rw [show (1-τ*R)*η+τ*(R*η) = η by ring]
    exact mul_right_cancel he

theorem shifted_path {a : ℝ} (ha : 0 < a) (z : ℝ) :
    Path S.modular (S.net.cut 0) (S.net.cut (parabola a z 0))
      (Flow.conj (S.weyl.op z 0) (S.cone.scale a)) where
  fix t := by
    have hv := S.vacuum_weyl z 0
    have hi : (S.weyl.op z 0)⁻¹ S.modular.vacuum = S.modular.vacuum := by
      rw [Weyl.inv, S.vacuum_weyl]
    simp only [Flow.conj, LinearIsometryEquiv.coe_mul, Function.comp_apply, hi,
      (S.cone_path ha).fix, hv]
  move := by
    let U := S.weyl.op z 0
    have he : conjugate U⁻¹ (S.net.cut 0) = S.net.cut 0 := by
      simpa only [U, Weyl.inv, neg_zero] using S.horizontal (-z)
    change conjugate (U * S.cone.scale a 1 * U⁻¹) _ = _
    rw [conjugate_mul, he, conjugate_mul, (S.cone_path ha).move]
    simpa only [Flow.zero, one_mul] using S.translate_cone ha z 0
  scale r hr t := by
    let D := S.modular.boost (S.net.cut 0) r
    have he : Commute D (S.weyl.op z 0) := by
      show D * _ = _ * D
      simpa only [mul_zero] using S.boost_weyl r hr z 0
    have hm : Commute (S.weyl.op z 0)⁻¹ D := he.inv_right.symm
    dsimp only [Flow.conj]
    rw [← mul_assoc, ← mul_assoc, he.eq, mul_assoc _ _ (S.cone.scale a t),
      (S.cone_path ha).scale _ hr, ← mul_assoc, mul_assoc, ← hm.eq]
    simp only [D, mul_assoc]

theorem shifted_flow {a : ℝ} (ha : 0 < a) (z d t : ℝ) :
    S.flow (parabola a z d) t = S.weyl.vertical (d*t) *
      (S.weyl.op z 0 * S.cone (a*t) * (S.weyl.op z 0)⁻¹) := by
  have he := S.translate_cone ha z d
  rw [conjugate_mul] at he
  have hz := S.translate_cone ha z 0
  rw [Flow.zero, one_mul] at hz
  rw [hz] at he
  have hm : conjugate (S.weyl.vertical.scale d 1) (S.net.cut (parabola a z 0)) =
      S.net.cut (parabola a z d) := by simpa only [Flow.scale, mul_one] using he
  exact (S.flat_path d).compose (S.shifted_path ha z) (S.path (Allowed.parabolic ha z d)) hm t

theorem normal_form {a : ℝ} (ha : 0 < a) (z d : ℝ) :
    S.flow (parabola a z d) 1 =
      S.weyl.normalForm S.cone a (-(a*z)) (d+a*z^2) := by
  rw [S.shifted_flow ha, mul_one, mul_one, S.apex_law.translate]
  unfold Weyl.normalForm
  simp only [S.weyl.vertical.add, mul_assoc]

end UniqueCFT.Geometry.Wedge.System
end
