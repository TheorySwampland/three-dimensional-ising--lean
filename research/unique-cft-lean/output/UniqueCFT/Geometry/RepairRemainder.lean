module

public import UniqueCFT.Geometry.RepairIntegral
public import UniqueCFT.Geometry.ArcLever

/-! The four arc interiors are estimated without a pressure bound at
the endpoints. One factor of the aperture comes from the geometric
lever, leaving a single unweighted error integral on each arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory Set FourArc
open scoped Topology

/-- A signed pressure error parametrized by fractions of the arc length.
The traversal speed and any cutoff are included in the density. -/
structure ArcPressure where
  density : ℝ → ℝ
  integrable : IntegrableOn density (Icc 0 1)

namespace ArcPressure

/-- Unweighted integral of the absolute error over the arc. -/
def mass (f : ArcPressure) : ℝ := ∫ t in Icc (0 : ℝ) 1, |f.density t|

/-- Torque of a pressure error on one signed arc. -/
def moment (f : ArcPressure) (p u v : Plane) (s : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, arm (arcPath p u v s t) (normal (arcAngle u v t)) * f.density t

theorem moment_bound (f : ArcPressure) {p u v : Plane} {s B : ℝ}
    (hb : ArmBound p u v s B) : |f.moment p u v s| ≤ B * f.mass := by
  have hi : Integrable (fun t => B * |f.density t|) (volume.restrict (Icc 0 1)) :=
    f.integrable.abs.const_mul B
  rw [moment, mass, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

end ArcPressure

/-- Errors on the four interior portions between angular contact windows. -/
structure RepairRemainder where
  first : ArcPressure
  second : ArcPressure
  third : ArcPressure
  fourth : ArcPressure

namespace RepairRemainder

def mass (f : RepairRemainder) : ℝ :=
  f.first.mass + f.second.mass + f.third.mass + f.fourth.mass

def moment (f : RepairRemainder) (R r a : ℝ) : ℝ :=
  f.first.moment (p₀ R r a) (n₀ a) (n₁ a) r +
  f.second.moment (p₁ R r a) (n₁ a) (n₂ a) (-R) +
  f.third.moment (p₂ R r a) (n₂ a) (n₃ a) r +
  f.fourth.moment (p₃ R r a) (n₃ a) (n₄ a) (-R)

/-- One factor of the aperture is gained before taking any limit. -/
theorem eventually_moment_bound :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R r : ℝ, 0 < R → 0 < r → ∀ f : RepairRemainder,
      |f.moment R r a| ≤ 96 * a * ((R + r) * f.mass) := by
  filter_upwards [eventually_arm_bound] with a h R r hR hr f
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h R r hR hr
  have ht := add_le_add (add_le_add (add_le_add (f.first.moment_bound h₁)
    (f.second.moment_bound h₂)) (f.third.moment_bound h₃)) (f.fourth.moment_bound h₄)
  unfold moment
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
  exact ht.trans_eq (by unfold mass; ring)

end RepairRemainder

/-- Data before integrating in the two radii. Both radii are positive,
and all ten angular functions and four interior errors are independent. -/
structure RepairSample where
  R : ℝ
  r : ℝ
  R_pos : 0 < R
  r_pos : 0 < r
  Y : ℝ
  Z : ℝ
  pressure : RepairPressure
  remainder : RepairRemainder

namespace RepairSample

def reduced (s : RepairSample) : RepairReading :=
  (s.pressure.read s.R s.r).reduce s.R s.r s.Y s.Z

def bulk (s : RepairSample) : ℝ := (s.R + s.r) * s.Y

def cost (s : RepairSample) : ℝ := (s.R + s.r) * s.remainder.mass

/-- Vanishing total rotational moment, including the interior contributions. -/
def Balanced (s : RepairSample) (a : ℝ) : Prop :=
  s.pressure.integral s.R s.r a s.Y s.Z + s.remainder.moment s.R s.r a = 0

theorem eventually_torque_bound :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ s : RepairSample, s.Balanced a →
      |s.reduced.torque a s.bulk| ≤ 96 * a * s.cost := by
  filter_upwards [RepairPressure.eventually_reduced, RepairRemainder.eventually_moment_bound]
    with a hp hr s h
  have he := hp s.pressure s.R s.r s.Y s.Z s.R_pos s.r_pos
  rw [reduced, bulk, ← he, eq_neg_of_add_eq_zero_left h, abs_neg]
  exact hr s.R s.r s.R_pos s.r_pos s.remainder

end RepairSample
end UniqueCFT.Geometry
end
