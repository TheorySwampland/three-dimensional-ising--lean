module

public import StressTensor.IsingIII.Covariance.Convolution
public import StressTensor.IsingIII.Covariance.Density
import StressTensor.Lower.Window.Grid
import UniqueCFT.Limit.Unit

/-! The exact leading term of the stress cross moment. For a fixed
lattice displacement, both physical sample points approach the same
center. Summing over displacements first leaves a compactly supported
Riemann sum for the full positive mesh. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {H G : Point 2 → Tensor}

/-- A fixed lattice displacement has vanishing physical length. The
summable envelope allows all displacements to be retained in the row. -/
theorem tendsto_shiftedRow (ht : HasStressTwoPoint ν z ℓ C K)
    (hH : IsTensorTest H) (hG : IsTensorTest G)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} {x : ι → Site} {p : Point 2}
    (ha : Tendsto a l (𝓝 0)) (hx : Tendsto (fun i => latticePoint (a i) (x i)) l (𝓝 p)) :
    Tendsto (fun i => shiftedRow ν ℓ H G (a i) (x i)) l
      (𝓝 (∑' d, latticeCovariance ν ℓ (H p) (G p) d)) := by
  refine tendsto_series ht hH hG (w := fun i d => latticePoint (a i) (d + x i)) hx ?_
  intro d
  refine tendsto_pi_nhds.mpr fun k => ?_
  simpa only [latticePoint, Pi.add_apply, Int.cast_add, mul_add, zero_mul, zero_add] using
    (ha.mul_const (d k : ℝ)).add (tendsto_pi_nhds.mp hx k)

/-- Leading cross moment for two arbitrary tensor tests, including
overlapping supports. The density is integrable by `integrable_density`. -/
theorem tendsto_cross_moment (ht : HasStressTwoPoint ν z ℓ C K)
    (hH : IsTensorTest H) (hG : IsTensorTest G) :
    Tendsto (fun a => a ^ 3 * (∫ σ, stressSum ℓ H a σ * stressSum ℓ G a σ ∂ν.val.toMeasure))
      (𝓝[>] 0) (𝓝 (∫ u, ∑' d : Site, latticeCovariance ν ℓ (H u) (G u) d)) := by
  apply UniqueCFT.tendsto_of_vanishing_mesh
  intro a ha
  have hl : Lower.Window.Along a (fun j => shiftedRow ν ℓ H G (a j))
      (fun u => ∑' d, latticeCovariance ν ℓ (H u) (G u) d) := by
    intro s hs p x hx
    exact tendsto_shiftedRow ht hH hG (x := x) (ha.2.comp hs) hx
  refine (hl.integral ha hH.1.isCompact
    (fun _ _ hy => shiftedRow_zero (image_eq_zero_of_notMem_tsupport hy)) ?_).congr
    (fun j => (cross_moment_eq ν ℓ (ha.1 j) hH hG).symm)
  intro j
  obtain ⟨S, hS⟩ := Agreement.finite_tensor (ha.1 j) hH
  exact ⟨S, fun x hx => shiftedRow_zero (hS x hx)⟩

/-- Exact leading second moment, with the same lattice units throughout. -/
theorem tendsto_second_moment (ht : HasStressTwoPoint ν z ℓ C K)
    (hH : IsTensorTest H) :
    Tendsto (fun a => a ^ 3 * (∫ σ, (stressSum ℓ H a σ) ^ 2 ∂ν.val.toMeasure))
      (𝓝[>] 0) (𝓝 (∫ u, ∑' d : Site, latticeCovariance ν ℓ (H u) (H u) d)) := by
  simpa only [sq] using tendsto_cross_moment ht hH hH

end StressTensor.IsingIII.Covariance
