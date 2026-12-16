module

public import UniqueCFT.Conformal.Pressure.Rail

/-! Uniform access to the upper rail at an arbitrary interior point.
The pair is allowed to depend on the point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def UpperRoom (G : Ground H) (a : ℝ) : Prop :=
  ∀ {L : ℝ} {i j : Rails.GuardedPair a L}, i ≤ j → ∀ x ∈ Ioo 0 L,
    LocalRoom G (join (G.net.alg i.val.lower) (G.net.alg (tails a L))) j.val.g x

end UniqueCFT.Entropy.Pressure
end
