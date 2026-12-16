module

public import UniqueCFT.Entropy.Inner.Far.Barrier
public import UniqueCFT.Entropy.Inner.Rectangle.Clip

/-! A single cost for every geometrically separated pair used in
the two cuts at a fixed radius. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

def Fees (g : Column) (r : ℝ) {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (S : Finset ι → Finset ι → ℝ) (p : ι → ℂ) (e : ℝ) : Prop :=
  ∀ {A B : Set ℂ}, g.fee r A B → Budget U S (clip U p A) (clip U p B) e

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
