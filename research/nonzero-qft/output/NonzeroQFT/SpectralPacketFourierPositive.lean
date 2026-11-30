module

public import NonzeroQFT.SpectralPacketFourierGram
public import NonzeroQFT.SpectralPacketFourierWindow
public import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Positivity of the spatial integral of a stationary kernel -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexOrder

namespace NonzeroQFT

/-- The integral of an integrable, continuous stationary kernel is real and
nonnegative if all finite Gram forms with real coefficients are real and nonnegative. -/
theorem spectralPacket_integral_nonneg_of_gram {F : (Fin 2 → ℝ) → ℂ}
    (hF : Continuous F) (hI : Integrable F)
    (hGram : ∀ (ι : Type) [Fintype ι] (x : ι → Fin 2 → ℝ) (d : ι → ℝ),
      0 ≤ ∑ i, ∑ j, (d i * d j) • F (x i - x j)) :
    0 ≤ ∫ y, F y := by
  have hL (L : ℂ →L[ℝ] ℝ) (hp : ∀ z : ℂ, 0 ≤ z → 0 ≤ L z) :
      0 ≤ L (∫ y, F y) := by
    rw [← L.integral_comp_comm hI]
    apply integral_nonneg_of_window (L.integrable_comp hI)
    intro r hr
    apply spectralPacket_setIntegral_gram_nonneg volume isCompact_Icc
      (Set.nonempty_Icc.mpr (fun _ => (neg_nonpos.mpr hr.le).trans hr.le))
      (fun p => L (F (p.1 - p.2))) (L.continuous.comp (hF.comp (continuous_fst.sub continuous_snd)))
    intro ι _ x d
    have hh := hp _ (hGram ι x d)
    simpa only [map_sum, map_smul, smul_eq_mul] using hh
  have hre := hL Complex.reCLM (fun _ h => h.1)
  have him := hL Complex.imCLM (fun _ h => h.2.le)
  have hneg := hL (-Complex.imCLM) (fun _ h => neg_nonneg.mpr h.2.ge)
  exact ⟨hre, him.antisymm (neg_nonneg.mp hneg)⟩

end NonzeroQFT
