module

public import UniqueCFT.Geometry.ArcMoment
public import UniqueCFT.Geometry.RepairTorque
public import Mathlib.Basic.Real.Sign

/-! Signed pressure moments at the ends of a short arc. Each pressure
profile can carry its own angle cutoff and scale factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory

/-- Pressure relative to the bulk value on one side of a joint. The
measure incorporates the angle cutoff. The density may have either sign. -/
structure AngularPressure where
  measure : Measure ℝ
  density : ℝ → ℝ
  sine_integrable : Integrable (fun φ => sin φ * density φ) measure
  cosine_integrable : Integrable (fun φ => cos φ * density φ) measure

namespace AngularPressure

def sine (f : AngularPressure) : ℝ := ∫ φ, sin φ * f.density φ ∂f.measure

def cosine (f : AngularPressure) : ℝ := ∫ φ, cos φ * f.density φ ∂f.measure

/-- Contribution of one wing to the rotational moment. The parameter δ
is −1 on the incoming wing and +1 on the outgoing wing. -/
def moment (f : AngularPressure) (p : Plane) (θ s δ : ℝ) : ℝ :=
  ∫ φ, (-Real.sign s) * arm
    (circleArc p (normal θ) s (θ + δ * Real.sign s * φ))
    (normal (θ + δ * Real.sign s * φ)) * f.density φ ∂f.measure

/-- Exact decomposition of the moment. No small-angle approximation is
made in either pressure integral. -/
theorem moment_eq (f : AngularPressure) (p : Plane) (θ : ℝ)
    {s δ : ℝ} (hs : s ≠ 0) (hδ : δ = -1 ∨ δ = 1) :
    f.moment p θ s δ = -Real.sign s * arm p (normal θ) * f.cosine +
      δ * (dot p (normal θ) - s) * f.sine := by
  let c := -Real.sign s * arm p (normal θ)
  let d := δ * (dot p (normal θ) - s)
  have he (φ : ℝ) :
      (-Real.sign s) * arm
        (circleArc p (normal θ) s (θ + δ * Real.sign s * φ))
        (normal (θ + δ * Real.sign s * φ)) * f.density φ =
      c * (cos φ * f.density φ) + d * (sin φ * f.density φ) := by
    rw [arm_circleArc]
    unfold c d
    rcases hs.lt_or_gt with h | h
    · rw [sign_of_neg h]
      rcases hδ with rfl | rfl <;> simp only [neg_mul, one_mul, neg_neg, cos_neg, sin_neg] <;> ring
    · rw [sign_of_pos h]
      rcases hδ with rfl | rfl <;> simp only [neg_mul, one_mul, cos_neg, sin_neg] <;> ring
  unfold moment
  simp_rw [he]
  rw [integral_add (f.cosine_integrable.const_mul c) (f.sine_integrable.const_mul d),
    integral_const_mul, integral_const_mul]
  rfl

end AngularPressure

/-- Incoming and outgoing pressure profiles of a single contact. -/
structure JointPressure where
  before : AngularPressure
  after : AngularPressure

/-- Angular readings with their orientation signs fixed by the two radii. -/
def JointPressure.read (u : JointPressure) (s t : ℝ) : JointReading :=
  ⟨u.before.sine, u.after.sine, -(Real.sign s * u.before.cosine + Real.sign t * u.after.cosine)⟩

/-- The two pressure corrections to the bulk torque at one contact. -/
def JointPressure.moment (u : JointPressure) (p : Plane) (θ s t : ℝ) : ℝ :=
  u.before.moment p θ s (-1) + u.after.moment p θ t 1

/-- The angular integrals plus the constant-pressure jump give exactly
the joint formula (8), with the sign of the normal component unchanged
under interchange of the two radii. -/
theorem JointPressure.torque_eq (u : JointPressure) (p : Plane) {n : Plane}
    (hn : normal (angle n) = n) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (X Y : ℝ) :
    (u.read s t).torque (dot p n) (arm p n) s t X Y =
      dot p n * (X - Y) + u.moment p (angle n) s t := by
  rw [moment, AngularPressure.moment_eq _ _ _ hs (Or.inl rfl),
    AngularPressure.moment_eq _ _ _ ht (Or.inr rfl), hn]
  simp only [read, JointReading.torque]
  ring

end UniqueCFT.Geometry
end
