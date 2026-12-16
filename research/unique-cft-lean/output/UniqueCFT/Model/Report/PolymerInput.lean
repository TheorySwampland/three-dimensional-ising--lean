module

public import UniqueCFT.Lattice.Report.Polymer.Signal
public import UniqueCFT.Lattice.Report.Polymer.Cost
public import UniqueCFT.Lattice.Report.Polymer.Actual
public import UniqueCFT.Model.Report.PolymerChart

/-! Approximation of one strong coordinate by actual input kernels.
Both the alphabet and the chosen analytic update remain fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {r s : ℝ} [Fact (1 < r)] [Fact (1 < s)]

def Accessible (D : Radial.Step P n w a) (hr : w.value < r) (x : RealSpace P.menu.A r) : Prop :=
  ∀ ε > (0:ℝ), ∃ (d : ℕ) (F : Frame D d) (z : RealSpace P.menu.A r),
    embedding a w hr z = F.W.radial w a ∧ dist z x < ε

def Furnished (D : Radial.Step P n w a) (hr : w.value < r) (hs : r < s) : Prop :=
  ∀ x : RealSpace P.menu.A r, Accessible D hr x → ∃ Q δ M τ, Fit D hr hs x Q δ M τ

end UniqueCFT.Report.Polymer.RealSpace
end
