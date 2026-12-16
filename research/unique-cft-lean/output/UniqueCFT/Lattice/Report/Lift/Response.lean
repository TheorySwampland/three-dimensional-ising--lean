module

public import UniqueCFT.Lattice.Report.Lift.Direction

/-! First variation of a single continuum block. The gain is allowed
an independent variation so that the fixed and calibrated responses
use the same finite polynomial in the fine instrument rows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} (K : Kernel P.menu.A) (L : Direction P i)
    (n : ℕ) (hn : 0 < n) (Δ α β : ℝ) (b : P.menu.A) (X : TemperedField)

/-- Probability of the letter after a first-order perturbation of each
fine row and the gain. The expression is real-valued for every z. -/
def variation (z : ℝ) : ℝ :=
  ∑ x : Table n P.menu.A,
    (∏ j : Index n,
      let Y := Coupling.shift (latticePoint 1 j.val) (fine n hn Δ X)
      (K Y).mass (x j) + z * L.val (x j) Y) *
      (((P.menu.rule i).block n (α + z*β) P.menu.mark x).mass b)

/-- Linear response of the coarse instrument in the two directions. -/
def response : ℝ := deriv (variation K L n hn Δ α β b X) 0

end UniqueCFT.Report.Lift
end
