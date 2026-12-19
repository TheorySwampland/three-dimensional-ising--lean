module

public import StressTensor.IsingIII.Covariance.Integral
public import StressTensor.IsingIII.Covariance.Projection.Pairing

/-! The long-wavelength response of the original one-ring stress. The
constant and quadratic pieces are subtracted at each lattice site.
The resulting cubic coefficient sees exactly the transverse traceless
polarizations of the two tests. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ} {A D : Tensor} {k : Point 2}

theorem integral_response (C : ℝ) (hk : k ≠ 0) (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) :
    (∫ x, C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) * wave k x) =
      Real.pi ^ 2 * C * radius k ^ 3 / 24 * contract A (tt k D) := by
  have he (x : Point 2) :
      C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) * wave k x =
        C * (Plane.kernel A D x * wave k x) := by
    rw [Plane.kernel, div_eq_mul_inv]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_wave hk hA htA hD htD]
  ring

/-- Long-wavelength response with the same two-point coefficient as the
given realization. The sum is over all displacements, including zero. -/
theorem long_wave (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (hk : k ≠ 0) :
    (∀ a : ℝ, 0 < a → Summable (fun y : Site => |latticeCovariance ν ℓ A D y *
      (Real.cos (a * (k ⬝ᵥ latticePoint 1 y)) - 1 + (a * (k ⬝ᵥ latticePoint 1 y)) ^ 2 / 2)|)) ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ * ∑' y, latticeCovariance ν ℓ A D y *
      (Real.cos (a * (k ⬝ᵥ latticePoint 1 y)) - 1 + (a * (k ⬝ᵥ latticePoint 1 y)) ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 * C * radius k ^ 3 / 24 * contract A (tt k D))) := by
  obtain ⟨hs, _, hl⟩ := wave_limit hT.stressTwoPoint hA htA hD htD k
  rw [integral_response C hk hA htA hD htD] at hl
  simpa only [wave_site] using And.intro hs hl

/-- With the same polarization on both sides, a vanishing cubic response is
equivalent to the absence of a transverse traceless component. -/
theorem long_wave_zero_iff (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hA : A.IsSymm) (htA : A.trace = 0) (hk : k ≠ 0) :
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ * ∑' y, latticeCovariance ν ℓ A A y *
      wave k (latticePoint a y)) (𝓝[>] 0) (𝓝 0) ↔ tt k A = 0 := by
  have hl := (wave_limit hT.stressTwoPoint hA htA hA htA k).2.2
  rw [integral_response C hk hA htA hA htA] at hl
  have hr := UniqueCFT.radius_pos_of_ne k hk
  have hn : Real.pi ^ 2 * C * radius k ^ 3 / 24 ≠ 0 := by positivity
  rw [← contract_tt_eq_zero_iff hk]
  constructor
  · exact fun hz => (mul_eq_zero.mp (tendsto_nhds_unique hl hz)).resolve_left hn
  intro hz
  rwa [hz, mul_zero] at hl

end StressTensor.IsingIII.Covariance
