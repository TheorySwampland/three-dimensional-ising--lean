module

public import UniqueCFT.Lattice.Report.PinJoin
public import UniqueCFT.Lattice.Report.Translate

/-! A completely fixed block is an admissible outcome in the same
local comparison as a noisy letter. Its conditional error is zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern cylinder)
open Collar (givenPins pin pin_integral normalizedAt_const normalizedAt_test)
open scoped Classical

variable {D B : Finset Site} {ε : ℝ}

theorem forgets_pin (ν : CriticalState) (a : Pattern D) (h : 0 ≤ ε) :
    Forgets ν D D (pin a) ε := by
  intro B _ L M f _ _ hf _ _ _ hp hq
  have hL : weightedMean ν (fun σ => L σ * pin a σ) f = f (extendSpin D a) :=
    (givenPins_eq_weighted ν a L f).symm.trans ((normalizedAt_test ν a L f).symm.trans
      (normalizedAt_const ν a (hp.trans_eq (pin_integral ν a L)) hf))
  have hM : weightedMean ν (fun σ => M σ * pin a σ) f = f (extendSpin D a) :=
    (givenPins_eq_weighted ν a M f).symm.trans ((normalizedAt_test ν a M f).symm.trans
      (normalizedAt_const ν a (hq.trans_eq (pin_integral ν a M)) hf))
  rwa [hL, hM, sub_self, abs_zero]

end UniqueCFT.Report
end
