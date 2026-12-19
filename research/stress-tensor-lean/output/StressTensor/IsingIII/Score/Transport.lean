module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import StressTensor.Shear.Fusion.Probe
import StressTensor.Shear.Fusion.Action
import StressTensor.Ward.Dilation
import Mathlib.Tactic.Ring

/-! Transport a fixed probe as a density. The joint change of variables
preserves the original magnetic law, even for coincident input probes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Shear.Fusion (transport sample_transport)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- A translated and rescaled compact window is still compactly supported. -/
theorem transport_compact (p : Point 2) {s : ℝ} (hs : 0 < s) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (transport p hs f : Point 2 → ℝ) :=
  ((Lower.rescale_compact hs hf).comp_homeomorph (Homeomorph.subRight p)).smul_left
    (f := fun _ => (s ^ 3)⁻¹)

/-- The density factors cancel the volume change in each slot.
Only the two magnetic scaling dimensions remain. -/
theorem pair_transport (h : IsMagneticCFTLimit ν z μ R Δ) (p : Point 2)
    {s : ℝ} (hs : 0 < s) (f g : RealTest) :
    s ^ (2 * Δ) * mixedMoment μ ![transport p hs f, transport p hs g] =
      mixedMoment μ ![f, g] := by
  have hm := (UniqueCFT.Radial.sample_preserving h.2.2.1.1 (-Real.log s)).comp
    (Ward.shift_preserving h.1.1 h.2.1.nonzero p)
  have hc : Continuous (fun ω : TemperedField => ω f * ω g) :=
    (continuous_eval_const f).mul (continuous_eval_const g)
  have he := integral_map (μ := μ.toMeasure) hm.measurable.aemeasurable
    hc.measurable.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [he, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Function.comp_apply, sample_transport Δ p hs]
  rw [show 2 * Δ = Δ + Δ by ring, Real.rpow_add hs]
  ring

end StressTensor.IsingIII.Score
end
