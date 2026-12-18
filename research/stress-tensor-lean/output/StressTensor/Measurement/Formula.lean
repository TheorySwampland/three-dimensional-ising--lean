module

public import StressTensor.Measurement.Axis
public import StressTensor.Measurement.Pair
public import StressTensor.Measurement.Triple

/-! Eliminate the common calibration and all powers of the lattice mesh.
The quotient uses ordinary products, with no subtraction of Wick terms. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

/-- At a fixed nonzero distance the two occurrences of the shear unit cancel. -/
theorem reading_eq (ν : CriticalState) {d : ℝ} (hd : 0 < d)
    {n : ℕ} (hn : 0 < n) (hq : 0 < axialSpinCorrelation ν (2 * n))
    (hm : shearSpinCorrelation ν n ≠ 0) :
    (9 / (2 * Real.pi ^ 2)) * latticeDimension ν n ^ 2 *
        (((n : ℝ) ^ 6 * shearCorrelation ν n / d ^ 2) /
          ((n : ℝ) ^ 3 * shearSpinCorrelation ν n / (d * axialSpinCorrelation ν (2 * n))) ^ 2) =
      latticeStressCoefficient ν n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold latticeStressCoefficient latticeDimension
  dsimp only
  field_simp
  ring

theorem reading_limit (h : IsMagneticCFTLimit ν z μ R Δ)
    (hD : 0 < ℓ.1) (ht : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    Tendsto (latticeStressCoefficient ν) atTop (𝓝 C) := by
  have hd := dimension_pos h
  have hr := tendsto_shear_spin_ratio ht.separatedLimit ht.magneticThreePoint (axial_second h)
  have hx : 3 * Δ / Real.pi ≠ 0 := by positivity
  have hlim := (((dimension_limit h).pow 2).const_mul (9 / (2 * Real.pi ^ 2))).mul
    ((shear_limit ht.stressTwoPoint).div (hr.pow 2) (pow_ne_zero _ hx))
  have he : 9 / (2 * Real.pi ^ 2) * Δ ^ 2 * (2 * C / (3 * Δ / Real.pi) ^ 2) = C := by
    field_simp
    ring
  rw [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), axial_eventually_pos h,
    eventually_shear_spin_pos ht.separatedLimit ht.magneticThreePoint hd hD] with n hn hq hm
  exact reading_eq ν hD hn hq.2 hm.ne'

theorem eventually_defined (h : IsMagneticCFTLimit ν z μ R Δ) (hD : 0 < ℓ.1)
    (hC : 0 < C) (ht : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∀ᶠ n in atTop, 0 < axialSpinCorrelation ν n ∧ 0 < axialSpinCorrelation ν (2 * n) ∧
      0 < shearCorrelation ν n ∧ shearSpinCorrelation ν n ≠ 0 := by
  filter_upwards [axial_eventually_pos h, shear_eventually_pos ht.stressTwoPoint hC,
    eventually_shear_spin_pos ht.separatedLimit ht.magneticThreePoint (dimension_pos h) hD]
    with n hq ha hm
  exact ⟨hq.1, hq.2, ha, hm.ne'⟩

end StressTensor.Measurement
end
