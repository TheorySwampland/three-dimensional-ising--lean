module

public import StressTensor.Local.Fourier.Basic
public import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit

/-! Conversion of the detector's axial spin unit to any witness of the
magnetic limit. The limiting unit is fixed by the two-point function at
physical radius one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open scoped Topology

def factor (ν : CriticalState) (z : ℝ → NormalizationFactor) (s : ℕ) :=
  ((z (s:ℝ)⁻¹ : ℝ) * Real.sqrt (axialCorrelation ν s))⁻¹

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {s : ℕ}

theorem factor_tendsto (h : IsMagneticCFTLimit ν z μ R Δ) :
    Tendsto (factor ν z) atTop (𝓝 1) := by
  have ht := ((axial_limit h.1.1 h.2.1.nonzero h.2.2.1 zero_lt_one
    (v := fun _ => 1) tendsto_const_nhds).comp mesh).sqrt
  have hu : Tendsto (fun s : ℕ => (z (s:ℝ)⁻¹ : ℝ) * Real.sqrt (axialCorrelation ν s))
      atTop (𝓝 1) := by
    rw [Real.one_rpow,Real.sqrt_one] at ht
    refine ht.congr fun s => ?_
    simp only [Function.comp_apply, one_div, inv_inv, Nat.floor_natCast,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (z (s:ℝ)⁻¹).property.le]
  have hlim := hu.inv₀ one_ne_zero
  rw [inv_one] at hlim
  exact hlim

theorem amplitude_unit (ν : CriticalState) (i : Site) :
    Affine.strength ν s i =
      (Real.sqrt ((s:ℝ)^3) * Real.sqrt (axialCorrelation ν s))⁻¹ := by
  change Real.sqrt (1 / ((s:ℝ)^3 * axialCorrelation ν ⌊(s:ℝ)⌋₊)) = _
  rw [
    Nat.floor_natCast, one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity)]

theorem sample_probe (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hs : 0 < s) (M : ℕ) (φ : RealTest) :
    sample s M φ = factor ν z s • Ward.probe (Affine.domain s M) (Affine.strength ν s) z
      (s:ℝ)⁻¹ φ := by
  have hz := (z (s:ℝ)⁻¹).property
  have hq : 0 < axialCorrelation ν s := by
    simpa only [Nat.floor_natCast] using UniqueCFT.Overlap.axial_pos ν s
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  ext i
  rw [sample_apply, PiLp.smul_apply, smul_eq_mul, Ward.probe, WithLp.ofLp_toLp,
    amplitude_unit ν, factor]
  field_simp
  rw [Real.sq_sqrt (by positivity), one_div, mul_div_cancel_right₀ _ hz.ne']

end StressTensor.Local.Fourier
end
