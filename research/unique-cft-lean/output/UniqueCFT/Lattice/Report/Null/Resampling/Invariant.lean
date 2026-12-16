module

public import UniqueCFT.Lattice.Report.Null.Resampling.Shift
public import UniqueCFT.Lattice.Report.Null.Resampling.ShiftBalance
public import UniqueCFT.Lattice.Report.Null.Resampling.RegularSpan

/-! The resampling null space is invariant under every lattice
translation for all coefficients in the closed physical span. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [Fintype Y] (B : Base A) (w : Weight)

theorem extended_shift (a : Y) (q : A ⊗[ℝ] Space Y) (h : RegularEnergy w a q) (i : Site) :
    ∀ x ∈ extended B w a q, shiftA A Y i x ∈ extended B w a q :=
  extended_shift_of_balance B w a q i (shift_balance B w a q h i)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    (a : P.menu.A) (q : A ⊗[ℝ] Space P.menu.A)

theorem extended_shift_of_span (h : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure) (i : Site) :
    ∀ x ∈ extended B w a q, shiftA A P.menu.A i x ∈ extended B w a q :=
  extended_shift B w a q (regularEnergy_of_span w a q h) i

end UniqueCFT.Report.Null.Resampling
end
