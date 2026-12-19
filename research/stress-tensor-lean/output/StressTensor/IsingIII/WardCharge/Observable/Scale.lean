module

public import StressTensor.Unit.Transfer

/-! Transfer the physical smeared limit back to a converging pair of
microscopic units. The same diagonal correction works at every arity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {T : StressInsertion}
    {L : ℝ → ℝ × ℝ} {ℓ : ℝ × ℝ}

/-- Both shear coefficients may vary with the inverse mesh. -/
theorem varying_smeared (ht : HasSmearedLimit ν z ℓ T) (hℓ : ℓ.1 ≠ 0 ∧ ℓ.2 ≠ 0)
    (hl : Tendsto L atTop (𝓝 ℓ)) : Unit.SmearedScaleLimit ν z L T := by
  have hd := (tendsto_const_nhds (x := ℓ.1)).div (Unit.scale_tendsto hl).fst_nhds hℓ.1
  have hf := (tendsto_const_nhds (x := ℓ.2)).div (Unit.scale_tendsto hl).snd_nhds hℓ.2
  rw [div_self hℓ.1] at hd
  rw [div_self hℓ.2] at hf
  intro m f hc H hH
  have ha := (hf.mul (ht m f hc H hH)).add
    ((hd.sub hf).mul (ht m f hc _ (Unit.diag_test hH)))
  rw [sub_self, zero_mul, one_mul, add_zero] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a h
  exact (Unit.smear_conversion_ne ν z hℓ (L a⁻¹) h hH hc).symm

end StressTensor.IsingIII.WardCharge.Observable
end
