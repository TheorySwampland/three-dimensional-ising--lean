module

public import UniqueCFT.Geometry.RepairInterior

/-! Split an interior into angular shells measured from the nearer
endpoint. The incoming and outgoing readings share the same sign
convention as the contact moments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairField

open Real Set MeasureTheory

variable (F : RepairField) {p u v : Plane} {s β : ℝ}

def halfMass (p u : Plane) (s δ β L : ℝ) : ℝ :=
  ∫ φ in (β / 2)..(L / 2), F.drop p u s δ φ

theorem integrable_drop (p u : Plane) (s δ a b : ℝ) :
    IntervalIntegrable (F.drop p u s δ) volume a b :=
  F.integrable_deficit (continuous_position p (angle u) s δ) s a b

theorem reverse (hu : normal (angle u) = u) (hv : normal (angle v) = v)
    (hd : 0 < s * (angle v - angle u)) (p : Plane) (φ : ℝ) :
    F.drop p u s 1 (opening u v - φ) =
    F.drop (arcEnd p u v s) v s (-1) φ := by
  have he : angle u + 1 * Real.sign s * (opening u v - φ) =
      angle v + (-1) * Real.sign s * φ := by
    rw [one_mul, mul_sub, signed_opening hd]
    ring
  rw [drop, drop, position, position, hu, hv, he, reanchor]

theorem halves (hu : normal (angle u) = u) (hv : normal (angle v) = v)
    (hd : 0 < s * (angle v - angle u)) (hb : 0 ≤ β) (hw : β ≤ opening u v)
    (hp : ∀ θ, 0 ≤ F.deficit s (circleArc p u s θ)) :
    (F.middle p u v s β).mass =
      F.halfMass p u s 1 β (opening u v) +
        F.halfMass (arcEnd p u v s) v s (-1) β (opening u v) := by
  have hi := F.integrable_drop p u s 1
  have he := intervalIntegral.integral_comp_sub_left
    (a := β/2) (b := opening u v/2) (F.drop p u s 1) (opening u v)
  rw [show opening u v - opening u v / 2 = opening u v / 2 by ring] at he
  simp_rw [F.reverse hu hv hd p] at he
  rw [F.mass hu hd hb hw hp, halfMass, halfMass, he,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

end UniqueCFT.Geometry.RepairField
end
