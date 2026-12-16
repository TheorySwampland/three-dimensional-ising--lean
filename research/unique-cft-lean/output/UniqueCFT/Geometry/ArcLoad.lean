module

public import UniqueCFT.Geometry.ArcSpeed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The horizontal integral for one graph section is exactly the
angular integral of the signed-radius weighted pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Filter Set MeasureTheory
open scoped Topology

/-- Pressure torque on a signed circular piece. -/
def arcLoad (F : Plane → ℝ) (p u v : Plane) (s : ℝ) : ℝ :=
  ∫ θ in angle u..angle v, s * F (circleArc p u s θ) * arm (circleArc p u s θ) (normal θ)

theorem arcPath_x_deriv (p u v : Plane) (s t : ℝ) :
    HasDerivAt (fun t => (arcPath p u v s t).1)
      (s * (angle v - angle u) * cos (arcAngle u v t)) t := by
  have hd := (((hasDerivAt_id' t).mul_const (angle v - angle u)).const_add (angle u))
  have hu := ((((hasDerivAt_sin (arcAngle u v t)).comp t hd).sub_const u.1).const_mul s).const_add p.1
  refine hu.congr_deriv ?_
  ring

theorem ArcTrace.integral {g : CapGraph} {p u v : Plane} {s : ℝ} (h : ArcTrace g p u v s)
    (F : Plane → ℝ) :
    (∫ x in p.1..(arcEnd p u v s).1, g.speed x * F (x, g.height x)) = arcLoad F p u v s := by
  let f := fun t => (arcPath p u v s t).1
  let f' := fun t => s * (angle v - angle u) * cos (arcAngle u v t)
  let G := fun x => g.speed x * F (x, g.height x)
  let H := fun θ => s * F (circleArc p u s θ) * arm (circleArc p u s θ) (normal θ)
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (arcPath_x_deriv p u v s t).continuousAt)
  have hi : (∫ t in (0 : ℝ)..1, (G ∘ f) t * f' t) = ∫ x in f 0..f 1, G x := by
    apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hc.continuousOn
      (fun t _ => arcPath_x_deriv p u v s t)
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
    exact fun t ht => (mul_pos h.direction (h.cos_pos ht)).le
  have hx : f 0 = p.1 := congrArg Prod.fst h.head
  have hy : f 1 = (arcEnd p u v s).1 := congrArg Prod.fst h.tail
  rw [hx, hy] at hi
  have hu := intervalIntegral.smul_integral_comp_add_mul
    (a := 0) (b := 1) H (angle v - angle u) (angle u)
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    at hu
  refine hi.symm.trans (Eq.trans ?_ hu)
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  filter_upwards [volume.ae_ne (1 : ℝ)] with t ht hz
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.lt_of_ne ht⟩
  have he := h.trace _ (mem_image_of_mem (arcPath p u v s) (Ioo_subset_Icc_self ht'))
  have ha : angle u + (angle v - angle u) * t = arcAngle u v t := by rw [arcAngle, mul_comm t]
  rw [ha]
  change g.speed (arcPath p u v s t).1 *
    F ((arcPath p u v s t).1, g.height (arcPath p u v s t).1) *
    (s * (angle v - angle u) * cos (arcAngle u v t)) =
    (angle v - angle u) * (s * F (arcPath p u v s t) * arm (arcPath p u v s t) (normal _))
  rw [he, Prod.mk.eta, ← h.speed ht']
  ring

end UniqueCFT.Geometry
end
