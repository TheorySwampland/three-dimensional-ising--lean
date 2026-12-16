module

public import UniqueCFT.Analysis.Repair.Parameter
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! A fractional linear change of variables for the two contacts.
The map is used to construct a physical sweep. No invariance of the
sampled lattice under a fractional linear map is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Complex

def bend (z : ℂ) := z / (1 + I*z/3)

def unbend (z : ℂ) := z / (1 - I*z/3)

end UniqueCFT.Geometry.RepairArc
end
