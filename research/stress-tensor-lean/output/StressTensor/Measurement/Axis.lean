module

public import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Measurement

/-! Axial measurements at a common mesh. The slowly varying factor in the
field unit is allowed to vary with n and cancels before taking logarithms. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {R : WightmanFamily 2}
    {Δ : ℝ}

theorem dimension_pos (h : IsMagneticCFTLimit ν z μ R Δ) : 0 < Δ :=
  lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
    (dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1

/-- Fix the mesh to 1/n, with the observation at b n lattice steps. -/
theorem axial_multiple (h : IsMagneticCFTLimit ν z μ R Δ) (b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (z (n : ℝ)⁻¹ : ℝ) ^ 2 * axialSpinCorrelation ν (b * n))
      atTop (𝓝 ((b : ℝ) ^ (-2 * Δ))) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have ht := axial_limit h.1.1 h.2.1.nonzero h.2.2.1
    (Nat.cast_pos.mpr hb) (v := fun _ => (b : ℝ)) tendsto_const_nhds
  refine (ht.comp hn).congr fun n => ?_
  simp only [Function.comp_apply, div_inv_eq_mul, ← Nat.cast_mul, Nat.floor_natCast]
  rfl

theorem axial_first (h : IsMagneticCFTLimit ν z μ R Δ) :
    Tendsto (fun n : ℕ => (z (n : ℝ)⁻¹ : ℝ) ^ 2 * axialSpinCorrelation ν n) atTop (𝓝 1) := by
  simpa only [one_mul, Nat.cast_one, Real.one_rpow] using axial_multiple h 1 one_pos

theorem axial_second (h : IsMagneticCFTLimit ν z μ R Δ) :
    Tendsto (fun n : ℕ => (z (n : ℝ)⁻¹ : ℝ) ^ 2 * axialSpinCorrelation ν (2 * n))
      atTop (𝓝 ((2 : ℝ) ^ (-2 * Δ))) := by
  simpa only [Nat.cast_ofNat] using axial_multiple h 2 (by decide)

theorem axial_eventually_pos (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∀ᶠ n in atTop, 0 < axialSpinCorrelation ν n ∧ 0 < axialSpinCorrelation ν (2 * n) := by
  filter_upwards [(axial_first h).eventually_const_lt one_pos,
    (axial_second h).eventually_const_lt (Real.rpow_pos_of_pos (by norm_num) _)] with n h₁ h₂
  have hp := sq_nonneg (z (n : ℝ)⁻¹ : ℝ)
  exact ⟨pos_of_mul_pos_right h₁ hp, pos_of_mul_pos_right h₂ hp⟩

theorem axial_ratio (h : IsMagneticCFTLimit ν z μ R Δ) :
    Tendsto (fun n : ℕ => axialSpinCorrelation ν n / axialSpinCorrelation ν (2 * n))
      atTop (𝓝 ((2 : ℝ) ^ (2 * Δ))) := by
  have ht := (axial_first h).div (axial_second h) (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_inv] at ht
  exact ht.congr fun n => mul_div_mul_left _ _ (pow_ne_zero _ (z (n : ℝ)⁻¹).property.ne')

theorem dimension_limit (h : IsMagneticCFTLimit ν z μ R Δ) :
    Tendsto (latticeDimension ν) atTop (𝓝 Δ) := by
  have ht := ((axial_ratio h).log (Real.rpow_pos_of_pos (by norm_num) _).ne').div_const
    (2 * Real.log 2)
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    show 2 * Δ * Real.log 2 / (2 * Real.log 2) = Δ by field_simp] at ht
  exact ht

end StressTensor.Measurement
end
