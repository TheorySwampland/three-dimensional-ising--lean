module

public import UniqueCFT.Geometry.RepairField

/-! All internal contact readings in one order: positive radius first,
negative radius second. The parameter δ specifies whether the positive
wing is incoming or outgoing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairField

open Real FourArc

def opposite (F : RepairField) (R r : ℝ) (p u : Plane) (δ β : ℝ) : WingReading :=
  let A := F.wing p (angle u) r δ β
  let B := F.wing p (angle u) (-R) (-δ) β
  ⟨(R+r) * (A.sine - F.bulk r), (R+r) * (B.sine - F.bulk R),
    (R+r) * (B.cosine - A.cosine)⟩

variable (F : RepairField) {R r : ℝ}

theorem opposite_first (hR : 0 < R) (hr : 0 < r) (a β : ℝ) :
    (F.sample hR hr a β).reduced.first =
      F.opposite R r (p₁ R r a) (n₁ a) (-1) β := by
  simp only [sample, RepairSample.reduced, RepairMeasurement.reduce, RepairPressure.read,
    pressure, joint, JointPressure.read, opposite, neg_neg, sign_of_pos hr,
    sign_of_neg (neg_lt_zero.mpr hR), neg_mul, one_mul]
  congr 1
  ring

theorem opposite_second (hR : 0 < R) (hr : 0 < r) (a β : ℝ) :
    (F.sample hR hr a β).reduced.second =
      F.opposite R r (p₂ R r a) (n₂ a) 1 β := by
  simp only [sample, RepairSample.reduced, RepairMeasurement.reduce, RepairPressure.read,
    pressure, joint, JointPressure.read, opposite, sign_of_pos hr,
    sign_of_neg (neg_lt_zero.mpr hR), neg_mul, one_mul]
  congr 1
  ring

theorem opposite_third (hR : 0 < R) (hr : 0 < r) (a β : ℝ) :
    (F.sample hR hr a β).reduced.third =
      F.opposite R r (p₃ R r a) (n₃ a) (-1) β := by
  simp only [sample, RepairSample.reduced, RepairMeasurement.reduce, RepairPressure.read,
    pressure, joint, JointPressure.read, opposite, neg_neg, sign_of_pos hr,
    sign_of_neg (neg_lt_zero.mpr hR), neg_mul, one_mul]
  congr 1
  ring

end UniqueCFT.Geometry.RepairField
end
