module

public import StressTensor.IsingIII.Fluctuation.CoeffContract
public import StressTensor.IsingIII.Covariance.Sum

/-! Exact pair coefficients for the stress sum on a positive mesh. The
summation only requires a common finite support of the sampled test, which
need not contain every anchor of the selected pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTModel.Ising3D
open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open Coeff

private theorem sum_hit {S : Finset Site} {f : Site → ℝ} (hf : ∀ z ∉ S, f z = 0)
    (x : Site) : ∑ z ∈ S, hit z x * f z = f x := by
  simp only [hit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  split
  · rfl
  next hx => exact (hf x hx).symm

/-- Mixed difference at a nearest-neighbor pair. Only the traceless part
of the diagonal entries at the two endpoints remains. -/
theorem mixed_axis (ℓ : ℝ × ℝ) {H : Point 2 → Tensor} {a : ℝ} (ha : 0 < a)
    (hH : IsTensorTest H) (x : Site) (i : Fin 3) (σ : SpinConfiguration) :
    mixed (stressSum ℓ H a) x (x + Pi.single i 1) σ =
      (-2 / ℓ.1) *
        ((H (latticePoint a x) i i - (H (latticePoint a x)).trace / 3) +
         (H (latticePoint a (x + Pi.single i 1)) i i -
           (H (latticePoint a (x + Pi.single i 1))).trace / 3)) *
        spinValue σ x * spinValue σ (x + Pi.single i 1) := by
  obtain ⟨S, hS⟩ := Agreement.finite_tensor ha hH
  have hs (z : Site) (hz : z ∉ S) :
      H (latticePoint a z) i i - (H (latticePoint a z)).trace / 3 = 0 := by
    simp [hS z hz]
  rw [funext (Covariance.stressSum_eq_sum ℓ hS)]
  simp only [mixed_sum, contract_axis]
  rw [← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, sum_hit hs]
  ring

/-- Mixed difference at a positive face diagonal. Each of the four corners
occurs once for each of the two orders of the matrix indices. -/
theorem mixed_face (ℓ : ℝ × ℝ) {H : Point 2 → Tensor} {a : ℝ} (ha : 0 < a)
    (hH : IsTensorTest H) (x : Site) (i j : Fin 3) (hij : i ≠ j) (σ : SpinConfiguration) :
    mixed (stressSum ℓ H a) x (x + Pi.single i 1 + Pi.single j 1) σ =
      (-2 / ℓ.2) *
        (H (latticePoint a x) i j + H (latticePoint a (x + Pi.single i 1)) i j +
          H (latticePoint a (x + Pi.single j 1)) i j +
          H (latticePoint a (x + Pi.single i 1 + Pi.single j 1)) i j) *
        spinValue σ x * spinValue σ (x + Pi.single i 1 + Pi.single j 1) := by
  obtain ⟨S, hS⟩ := Agreement.finite_tensor ha hH
  have hs (z : Site) (hz : z ∉ S) : H (latticePoint a z) i j = 0 := by
    simp [hS z hz]
  rw [funext (Covariance.stressSum_eq_sum ℓ hS)]
  simp only [mixed_sum, contract_face ℓ _ _ _ i j σ (hH.2.1 _) hij]
  rw [← Finset.mul_sum]
  simp only [corners, add_mul, Finset.sum_add_distrib, sum_hit hs]
  ring

end StressTensor.IsingIII.Fluctuation
end
