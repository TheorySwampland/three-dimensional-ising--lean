module

public import UniqueCFT.Lattice.Report.BoxGain
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A finite-dimensional analytic formula for the gain and the block
transition probabilities. Only the entries of single-site kernels
inside the fixed calibration box are queried. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D
open Response.Block (Table U)
open scoped Classical

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}

abbrev GainData (d n : ℕ) (A : Type) := Brook.Entry ↥(buffer d n) A → ℝ

namespace GainData

variable (p : NormalizationTest) (H : A → ℝ) {d n : ℕ} (anchor : ↥(buffer d n) → A)

def second (q : GainData d n A) : ℝ :=
  ∑ x, Brook.mass q anchor x * squareReading p H d n x

def gain (q : GainData d n A) : ℝ :=
  Real.exp (-(Real.log (second p H anchor q) * (1/2)))

theorem second_analytic {q : GainData d n A} (h : Brook.Positive q) :
    AnalyticAt ℝ (second p H anchor) q :=
  Finset.analyticAt_fun_sum _ fun x _ => (h.mass_analytic anchor x).mul analyticAt_const

theorem gain_analytic {q : GainData d n A} (h : Brook.Positive q)
    (he : 0 < second p H anchor q) : AnalyticAt ℝ (gain p H anchor) q :=
  (((analyticAt_log he).fun_comp (second_analytic p H anchor h)).mul
    (analyticAt_const (v := (1/2 : ℝ)))).neg.rexp

theorem at_entry (Q : Site → (Site → A) → Law A) (a : Site → A)
    (h : 0 < boxSecond p H d n Q a anchor) :
    gain p H anchor (Instrument.entry Q (buffer d n) a) = boxGain p H d n Q a anchor := by
  rw [boxGain, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h, ← Real.exp_neg]
  rfl

theorem block_analytic {q : GainData d n A} (hq : Brook.Positive q)
    (he : 0 < second p H anchor q) (F : Formula φ r m) (x : Table n A) (b : A) :
    AnalyticAt ℝ (fun u => (F.block n (gain p H anchor u) H x).mass b) q := by
  let v := fun j => U n (F.test j) H x
  have hv := (gain_analytic p H anchor hq he).smul (analyticAt_const (v := v))
  exact ((F.regular b).2 _).fun_comp hv

end GainData
end UniqueCFT.Report
end
