module

public import UniqueCFT.Entropy.Loop.Fillet.Column

/-! A truncated core of the vertical sweep and the full-plane
normal flux that it measures in the exhaustion limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open MeasureTheory Set

def core (S : Finset Site → ℝ) (f : ℝ → ℝ → ℝ) (a b l q H T : ℝ) :=
  ∫ x in Ioc (-T) 0, column S f a b l q H x

def flux (S : Finset Site → ℝ) (f V : ℝ → ℝ → ℝ) (t x : ℝ) :=
  V t x * TwoSided.pressure S (under f t) (Complex.mk x (f t x))

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
