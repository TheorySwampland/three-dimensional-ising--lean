module

public import UniqueCFT.Entropy.Loop.Corner.Lower

/-! The straight-edge mass and the projected force of a general
rounded shoulder, both evaluated with the actual one-sided root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Inner.Polygon

def mass (S : Finset Site → ℝ) (β : ℝ) := ∫ x in Ioi (0:ℝ), Lo S β x

def oneForce (S : Finset Site → ℝ) (s β : ℝ) :=
  ∫ y in Ioi (0:ℝ), rootCost S (left s β) (-point s β y)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
