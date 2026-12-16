module

public import UniqueCFT.Geometry.RepairHeight

/-! Exact reduction of the five-junction torque formula for the signed
chain x | r | −R | r | −R | x, where x = R + 2r. Each measured sine
and cosine moment is kept separate until the common radius factor has
been extracted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter
open scoped Topology

/-- Angular moments of the two pressure errors at a joint. The entries
refer to the incoming and outgoing arcs in traversal order. -/
structure JointReading where
  /-- Incoming sine moment. -/
  before : ℝ
  /-- Outgoing sine moment. -/
  after : ℝ
  /-- Negative sum of the two cosine moments signed by the corresponding radii. -/
  normal : ℝ

/-- Five local readings on one repaired circle. -/
structure RepairMeasurement where
  start : JointReading
  first : JointReading
  second : JointReading
  third : JointReading
  finish : JointReading

/-- Formula (8) of the four-arc calculation. The two signed radii are
s and t. The constants u and w are the bulk readings Λ of the arcs. -/
def JointReading.torque (q : JointReading) (j v s t u w : ℝ) : ℝ :=
  j * (u - w - q.before + q.after) + s * q.before - t * q.after + v * q.normal

/-- Total torque of the five contacts, before any limiting replacement.
The bulk pressures are X at radius R + 2r, Y at r, and Z at R. -/
def RepairMeasurement.torque (m : RepairMeasurement) (R r a X Y Z : ℝ) : ℝ :=
  let x := R + 2 * r
  let f (q : JointReading) (p n : Plane) := q.torque (dot p n) (arm p n)
  open FourArc in
  f m.start (p₀ R r a) (n₀ a) x r X Y +
  f m.first (p₁ R r a) (n₁ a) r (-R) Y Z +
  f m.second (p₂ R r a) (n₂ a) (-R) r Z Y +
  f m.third (p₃ R r a) (n₃ a) r (-R) Y Z +
  f m.finish (p₄ R r a) (n₄ a) (-R) x Z X

/-- Reading on an interior contact after multiplication by d = R + r.
The positive and negative arc labels do not change when the traversal
order switches. -/
structure WingReading where
  /-- d times the sine excess L − Λ on the positive arc. -/
  pos : ℝ
  /-- d times the sine excess L − Λ on the negative arc. -/
  neg : ℝ
  /-- d times the normal-pressure difference. -/
  pressure : ℝ

/-- Residual torque of an interior joint in terms of its reduced readings.
Direction is +1 for r to −R and −1 for −R to r. -/
def WingReading.turn (q : WingReading) (direction height lever : ℝ) : ℝ :=
  direction * (-height * q.pos + (1 + height) * q.neg) + lever * q.pressure

/-- Reduced observables for a four-arc experiment. They enter linearly,
so the same equations apply to common averages over the two radii. -/
structure RepairReading where
  /-- d times the outgoing sine moment at the initial same-sign joint. -/
  lower : ℝ
  first : WingReading
  second : WingReading
  third : WingReading
  /-- 2d times the incoming sine excess at the last joint. -/
  exit : ℝ

open FourArc

/-- Residual torque after telescoping the bulk pressures. -/
def RepairReading.torque (m : RepairReading) (a bulk : ℝ) : ℝ :=
  m.lower - bulk + m.first.turn 1 (height₁ a) (lever₁ a) +
    m.second.turn (-1) (height₂ a) (lever₂ a) +
    m.third.turn 1 (height₃ a) (lever₃ a) - m.exit

/-- Read the two radii always in the order positive, negative. -/
def RepairMeasurement.reduce (m : RepairMeasurement) (R r Y Z : ℝ) : RepairReading :=
  let d := R + r
  { lower := d * m.start.after
    first := ⟨d * (m.first.before - Y), d * (m.first.after - Z), d * m.first.normal⟩
    second := ⟨d * (m.second.after - Y), d * (m.second.before - Z), d * m.second.normal⟩
    third := ⟨d * (m.third.before - Y), d * (m.third.after - Z), d * m.third.normal⟩
    exit := 2 * d * (m.finish.before - Z) }

/-- Exact identity for every admissible angle and every choice of pressures.
In particular the interior normal differences all have the same orientation. -/
theorem RepairMeasurement.torque_eq (m : RepairMeasurement) (R r a X Y Z : ℝ)
    (h₁ : square (n₁ a) = 1) (h₃ : square (n₃ a) = 1) :
    m.torque R r a X Y Z = (m.reduce R r Y Z).torque a ((R + r) * Y) := by
  simp only [torque, RepairReading.torque, JointReading.torque, WingReading.turn, reduce,
    initial_arm, first_arm, second_arm, third_arm, terminal_arm,
    initial_height, first_height R r a h₁, second_height, third_height R r a h₃, terminal_height]
  ring

/-- The angular threshold is independent of radii and of the readings. -/
theorem eventually_torque_eq :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (m : RepairMeasurement) (R r X Y Z : ℝ),
      m.torque R r a X Y Z = (m.reduce R r Y Z).torque a ((R + r) * Y) := by
  filter_upwards [slope₁.unit, slope₃.unit] with a h₁ h₃ m R r X Y Z
  exact m.torque_eq R r a X Y Z h₁ h₃

end UniqueCFT.Geometry
end
