module

public import UniqueCFT.Lattice.Report.Insertion.FixedPart
public import UniqueCFT.Lattice.Report.Projection.Regroup

/-! Transfer of any exponentially localized insertion through one
full block at fixed gain. The reverse observable is the original
insertion at a fine site, after the complete coarse observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter
open Projection (bracket)
open scoped Classical

theorem fixedPart_bracket (w : Weight) (hw : w.value^8*(3/4)<1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a)
      (B : BlockMap P n w a D.slot D.parameter) {u : Space P.menu.A}, u ∈ B.domain →
      ∀ {r C : ℝ} (f : (Site → P.menu.A) → ℝ), Projection.Decay r C f → w.value^2*r < 1 →
      D.fixedPart u (bracket w a f) =
        ∑ k : Index n, bracket w a (D.reverse u (f ∘ Projection.shift k.val)) := by
  filter_upwards [eventually_fixedPart w hw,eventually_reverse_bracket w (cube_rate w hw)]
    with n hA hB ν p P a D B u hu r C f hf hr
  have hu' : u ∈ D.inputs := by rwa [D.inputs_eq_domain B]
  exact (hA D B hu _).trans (hB D hu' f hf hr)

end UniqueCFT.Report.Radial.Step
end
