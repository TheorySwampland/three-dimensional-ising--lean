module

public import UniqueCFT.Lattice.Report.Lift.Perturb
public import UniqueCFT.Lattice.Report.Projection.Mean

/-! The contribution from one translated entry of a perturbed kernel
to the logarithmic derivative of a finite table probability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}

def siteValue (μ : FieldLaw) (K : Kernel P.menu.A) (L : Direction P i)
    (S : Finset Site) (x : Site → P.menu.A) (j : Site) : ℝ :=
  (∫ X, L.val (x j) (Coupling.shift (latticePoint 1 j) X) * Lift.record K (S.erase j) x X
    ∂μ.toMeasure) / Projection.mass μ K S x

end UniqueCFT.Report.Lift
end
