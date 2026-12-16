module

public import UniqueCFT.Entropy.Pulse.Variation.Shape
public import UniqueCFT.Entropy.Pulse.Deformation

/-! The physical splitting property at one fixed marked interval.
No alteration of the exterior arms or of the two disks is allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k : ℝ} {u : Frames N Ω h τ k}

def Rejoins (c : DiskSeam u R) (V : RailMotion N Ω R) (s : Speed R h τ k) : Prop :=
  ∀ {l p r : Path} {f : Shape} {a : Rails (2*R) (duration h (l++p++r))},
    Path.Straight (l++p++r) → Outward s p f → a.Guarded → Placed s l p r f a →
      let z := c.station V l p r
      ∃ A, Apart A z.both ∧ z.start ≤ A ∧ z.finish ≤ A ∧ cap A z.both = exterior N a

end UniqueCFT.Entropy.Pulse.Variation
end
