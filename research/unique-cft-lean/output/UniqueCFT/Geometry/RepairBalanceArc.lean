module

public import UniqueCFT.Geometry.RepairSplit

/-! A single arc splits into its constant pressure, two contact
contributions, the middle term and the common straight-boundary term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairField

open Real MeasureTheory Set

variable (F : RepairField) {p u v : Plane} {s β : ℝ}

theorem arc_bulk (p u v : Plane) (s : ℝ) :
    arcLoad F.value p u v s =
      bulkTorque p u v s (F.bulk |s|) + bulkTorque p u v s F.straight +
      ∫ θ in angle u..angle v, F.correction p u s θ := by
  have hi := (continuous_arm p u s).intervalIntegrable (μ := volume) (angle u) (angle v)
  rw [arcLoad, bulkTorque, bulkTorque,
    ← intervalIntegral.integral_add (hi.const_mul _) (hi.const_mul _),
    ← intervalIntegral.integral_add ((hi.const_mul _).add (hi.const_mul _))
      (F.integrable_correction _ _ _ _ _)]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [bulk, correction, deficit]
  ring

theorem arc_split (p : Plane) (hu : normal (angle u) = u) (hv : normal (angle v) = v)
    (hd : 0 < s * (angle v - angle u)) (hb : 0 ≤ β) (hw : β ≤ |angle v - angle u|) :
    (F.wing p (angle u) s 1 β).moment p (angle u) s 1 +
      (F.middle p u v s β).moment p u v s +
      (F.wing (arcEnd p u v s) (angle v) s (-1) β).moment (arcEnd p u v s) (angle v) s (-1) =
      ∫ θ in angle u..angle v, F.correction p u s θ := by
  have hi := F.integrable_correction p u s
  rw [F.outgoing p hu s hb, F.incoming p u hv s hb, F.interior p hd hb hw,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem arc_balance (p : Plane) (hu : normal (angle u) = u) (hv : normal (angle v) = v)
    (hd : 0 < s * (angle v - angle u)) (hb : 0 ≤ β) (hw : β ≤ |angle v - angle u|) :
    arcLoad F.value p u v s =
      bulkTorque p u v s (F.bulk |s|) +
      F.straight * (dot (arcEnd p u v s) v - dot p u) +
      ((F.wing p (angle u) s 1 β).moment p (angle u) s 1 +
        (F.middle p u v s β).moment p u v s +
        (F.wing (arcEnd p u v s) (angle v) s (-1) β).moment
          (arcEnd p u v s) (angle v) s (-1)) := by
  rw [F.arc_bulk, bulkTorque_eq p s F.straight hu hv, F.arc_split p hu hv hd hb hw]

/-- The original disk carries no rotational arm even in a contact
window, so neither of the exterior wings changes the torque. -/
theorem base_wing (f : AngularPressure) (u : Plane) (s δ : ℝ)
    (hu : normal (angle u) = u) : f.moment (s • u) (angle u) s δ = 0 := by
  have he (θ : ℝ) : arm (circleArc (s • u) u s θ) (normal θ) = 0 := by
    rw [circleArc, arcEnd, arm_add, arm_smul, arm_smul, arm_sub, arm_self]
    ring
  simp only [AngularPressure.moment, hu, he, mul_zero, zero_mul, integral_zero]

end UniqueCFT.Geometry.RepairField
end
