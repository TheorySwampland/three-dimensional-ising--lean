module

public import UniqueCFT.Selection.Loop.RollFlow
public import UniqueCFT.Entropy.Roll.Front

/-! Finite-mesh readings on the common physical sample space. The
sample is ((time offset, phase), (outer radius, inner radius)). The
physical sweep length before normalization is h times the test weight.
Both readings use units of the active radius r. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Metric Real Geometry.Roll Entropy Entropy.Sweep Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe P Ω)

/-- Receiving arc with positive growth coefficient k or the full
fixed-radius arc when k is zero. -/
def frontRead (S : Finset Site → ℝ) (t x k h : ℝ) (a : RollPoint) :=
  let r := (a.2.1-a.2.2)/2
  let d := (a.2.2+r)/r
  Curve.reading S (exp (t+a.1.1)*r) (ball 0 1)
    (front d k (h*Q.weight a.2/r)) (g (-x) '' rear d a.1.2)

/-- Sending straight sweep with radius decreasing at rate κ. -/
def linearRead (S : Finset Site → ℝ) (t x κ h : ℝ) (a : RollPoint) :=
  let r := (a.2.1-a.2.2)/2
  let d := (a.2.2+r)/r
  Curve.reading S (exp (t+a.1.1)*r) (ball 0 1)
    (linear κ (h*Q.weight a.2/r)) (g x '' rear d a.1.2)

end UniqueCFT.Selection.AngularProbe
end
