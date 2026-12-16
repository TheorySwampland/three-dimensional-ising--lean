module

public import UniqueCFT.Entropy.Pulse.Short.Seam
public import UniqueCFT.Entropy.Pulse.Plate

/-! The local aperture in stationary coordinates. Both placements
will use exactly the same open remainder from the initial middle
region, even after the growing exterior has changed its shape. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Sliced (N : Net H) (Ω : H) (w : ℝ) (g f : Profile) (A A' B : Set Point) : Prop where
  split_old : join (Aperture.piece N w 0) (N.alg (A ∩ Short.outside w)) = N.alg A
  split_new : join (Aperture.piece N w f) (N.alg (A ∩ Short.outside w)) = N.alg A'
  separate : Apart (Aperture.piece N w 0) (N.alg (A ∩ Short.outside w))
  closed_old : ClosedOver (Aperture.piece N w 0) (N.alg (A ∩ Short.outside w))
  closed_new : ClosedOver (Aperture.piece N w f) (N.alg (A ∩ Short.outside w))
  test : (spatialGain Ω).test (N.alg (A ∩ Short.outside w))
  side : join (N.alg B) (N.alg (A ∩ Short.outside w)) = N.alg (leftover w g)

end UniqueCFT.Entropy.Pulse.Variation
end
