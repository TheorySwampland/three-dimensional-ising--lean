module

public import UniqueCFT.Entropy.Splice.Inward.Track
public import UniqueCFT.Lattice.Loop.ContactGate

/-! The local trial at the inward station. Inside the central strip
it is exactly the annular condition with both actual additions. On
the two sides the straight boxes leave space for the transverse cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Curve Set Metric

variable (p : Track)

def center := ground p.r p.b p.s p.d p.L

def addition (i : Bool) :=
  if i then left p.r p.b p.s p.d p.L else right p.r p.b p.s p.d

def core : Set ℂ :=
  {z ∈ p.center | |z.re| < p.ρ/2 ∧ |z.im| < 4*p.ρ ∧ p.r-p.ρ < dist z (pole p.r)}

def flank (i : Bool) : Set ℂ :=
  {z : ℂ | |z.im| < 4*p.ρ ∧ 0 < orient i z.re ∧ orient i z.re < 2*p.ρ ∧
    (p.ρ/2 ≤ orient i z.re ∨ z ∈ p.addition i)}

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
