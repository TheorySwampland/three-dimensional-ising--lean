module

public import UniqueCFT.Entropy.Loop.ForceSupport
public import UniqueCFT.Entropy.Repair.Contact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A bounded column about an isolated shoulder. The horizontal
coordinate for the comparison tubes is the negative of the real
part in the original shoulder coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric

def tilt (b : ℝ) := b * b ^ (1/12 : ℝ) / 100

def reach (b : ℝ) := b ^ (-(1/3) : ℝ)

def skew (β : ℝ) := 1/(32*reach β)

def up (p : ℝ) := Complex.mk 0 p

def align (r p : ℝ) (z : ℂ) := Complex.mk (-z.re) (z.im + r - p)

def shifted (β r p : ℝ) := {z : ℂ | z - up p ∈ Shoulder.left r (β/2)}

structure Column where
  N : ℝ
  β : ℝ
  b : ℝ
  φ : ℝ → ℝ

namespace Column

variable (g : Column)

def L := g.N * reach g.b

def L' := g.N * reach g.β

def ρ := tilt g.b * g.L / 100

def H := 10*g.L

def anchor (i : Bool) := if i then g.L' else -g.L

def height (r : ℝ) (i : Bool) :=
  if i then r * (1 / cos (g.β/2) - 1) - g.L' * tan (g.β/2) else 0

def bump (r p : ℝ) (i : Bool) :=
  ball (Complex.mk (-(g.anchor i)) (g.height r i - 3*g.ρ - p)) (6*g.ρ+p)

def top (r p : ℝ) := shifted g.β r p ∪ g.bump r p false ∪ g.bump r p true

def box (r : ℝ) :=
  {z : ℂ | -z.re ∈ Ioo (-(3*g.L)) (3*g.L') ∧ z.im ∈ Ioo (-g.H) (g.H-r/3)}

def bottom (r : ℝ) := {z : ℂ | z.im ≤ -r/3 + g.φ (-z.re)}

def B (r : ℝ) := (g.box r ∩ g.top r 0) \ g.bottom r

def U (r : ℝ) :=
  ((g.box r ∩ g.top r g.ρ) \ g.top r 0) ∩ {z : ℂ | -z.re ∈ Ioo (-g.L) g.L'}

def D (r : ℝ) := g.box r \ g.top r g.ρ

def V (r : ℝ) := g.box r ∩ g.bottom r

def P (r : ℝ) := g.box r \ shifted g.β r 0

def history (r p : ℝ) := g.B r ∪ (g.U r ∩ g.top r p)

def active (r p θ : ℝ) := -Shoulder.point r (g.β/2) (Shoulder.rise r θ) + up p

structure Valid : Prop where
  scale : 0 < g.N
  aperture : g.β ∈ Ioc 0 (1/1000000 : ℝ)
  edge : g.b ∈ Ioc 0 (g.β/4)
  floor : Measurable g.φ
  range : ∀ x, g.φ x ∈ Icc 0 (g.N/100)

end Column

end UniqueCFT.Entropy.Sweep.Inner.Far
end
