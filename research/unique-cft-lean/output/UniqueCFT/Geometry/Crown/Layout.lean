module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-! Two fixed tangency points at (±X,0) and two interior tangent
disks of radius d. The vertical opening lies inside the initial
stadium. The inner wing is the portion of the top between the disks.
The guard width δ can be much smaller than d. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown

open Set Metric

structure Layout where
  X : ℝ
  d : ℝ
  δ : ℝ
  s : ℝ
  c : ℝ
  R : ℝ
  positive : 0 < δ
  thin : 100*δ ≤ d
  wide : 10*d ≤ X
  room : X+10*d ≤ R
  sine : 0 ≤ s
  small : s ≤ 1/16
  cosine : 15/16 ≤ c
  upper : c ≤ 1
  unit : s^2 + c^2 = 1

def axis (i : Bool) (x : ℝ) := if i then x else -x

namespace Layout
variable (g : Layout)

/-- The horizontal coordinate is positive on the exterior side. -/
def offset (j : Bool) (z : ℂ) := axis j z.re - g.X

/-- Local coordinates at the tangency, along the outward tangent
and the outer normal, respectively. -/
def along (j : Bool) (z : ℂ) := g.c * g.offset j z - g.s * z.im

def above (j : Bool) (z : ℂ) := g.s * g.offset j z + g.c * z.im

def center (j : Bool) : ℂ := ⟨axis j (g.X - g.s*g.d), -g.c*g.d⟩
def disk (j : Bool) := ball (g.center j) g.d
def joint := g.disk true ∪ g.disk false

/-- This whole rectangular patch is required to belong to the
initial stadium. Its margin protects removal of the opening. -/
def patch : Set ℂ :=
  {z | |z.re| ≤ g.X+4*g.d ∧ -5*g.d ≤ z.im ∧ z.im ≤ -g.d}

def opening : Set ℂ :=
  {z | |z.re| ≤ g.X+3*g.d ∧ -4*g.d ≤ z.im ∧ z.im < -(3*g.d/2) ∧ z ∉ g.joint}

def middle (z : ℂ) : Prop :=
  -(3*g.d/2) ≤ z.im ∧ ∀ j, g.along j z ≤ 0

/-- A common enclosure of the rounded polygon family. At each end
the upper boundary has a strictly positive clearance in both cutting
bands. There is no regularity requirement away from the two ends. -/
def envelope : Set ℂ :=
  {z | ‖z‖ ≤ g.R ∧ ∀ j, g.above j z < 0 ∧
    (g.d ≤ |g.along j z| → g.above j z ≤ -4*g.δ)}

/-- The conditioning region B includes both tangent disks, the
interior band and its margin. The upper growth U and the remainder
V are assigned to opposite wings. -/
structure Split (U B V : Set ℂ) : Prop where
  cover : U ∪ B ∪ V ⊆ g.envelope
  patch : g.patch ⊆ B
  joints : g.joint ⊆ B
  upper : ∀ z ∈ U, |z.re| ≤ g.X ∧ 0 ≤ z.im
  outer : ∀ z ∈ V, g.X < |z.re| ∨ z.im < -4*g.d
  left : Disjoint U B
  right : Disjoint V B

/-- False is the inner wing, true the outer wing. -/
def wing (i : Bool) : Set ℂ :=
  {z | z ∈ g.envelope ∧ z ∉ g.joint ∧ z ∉ g.opening ∧
    (if i then ¬ g.middle z else g.middle z)}

def close (j : Bool) (z : ℂ) : Prop :=
  -(3*g.d/2) ≤ z.im ∧ |g.offset j z| ≤ 3*g.d/2

def keep (i : Bool) : Set ℂ :=
  {z | z ∈ g.wing i ∧ ∃ j, g.close j z}

def band (i j : Bool) : Set ℂ :=
  {z | z ∈ g.wing i ∧ g.close j z ∧ 5*g.d/4 ≤ axis i (g.offset j z)}

def guard (i : Bool) : Set ℂ :=
  {z | z ∉ g.wing i ∧ ∃ j, ∃ w ∈ g.band i j, dist z w < g.δ}

def endWing (i j : Bool) : Set ℂ :=
  {z | z ∈ g.keep i ∪ g.guard i ∧ 0 < axis j z.re}

def group (j : Bool) : Set ℂ := g.endWing false j ∪ g.disk j ∪ g.endWing true j

end Layout
end UniqueCFT.Geometry.Crown
end
