module

public import StressTensor.IsingIII.Covariance.Joint.Limit
public import StressTensor.IsingIII.Covariance.Joint.Test.Main

/-! The lattice base point and relative displacement are rounded
independently. The separated stress clause applies wherever the
displacement is nonzero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open scoped ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {A D : Tensor} {H F : Point 2 × Point 2 → ℝ}

/-- Subtract the even second jet of the slice through each base point.
The argument of H consists of the two original physical positions. -/
def subtracted (H : Point 2 × Point 2 → ℝ) (p : Point 2 × Point 2) : ℝ :=
  remainder (fun t => H (p.1, p.1 + t)) p.2

theorem controlled_subtracted (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    Controlled (subtracted H) :=
  ⟨Test.continuous hh, Test.support hc, Test.bound hh hc⟩

/-- The continuum pair density in the base and displacement variables. -/
def density (C : ℝ) (A D : Tensor) (F : Point 2 × Point 2 → ℝ) (p : Point 2 × Point 2) : ℝ :=
  C / radius p.2 ^ 6 * contract A (transform (inversionMatrix p.2) D) * F p

theorem tendsto_step (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (hc : Continuous F) (p : Point 2 × Point 2) (hx : p.2 ≠ 0) :
    Tendsto (fun a => step (latticeCovariance ν ℓ A D) F a p) (𝓝[>] 0)
      (𝓝 (density C A D F p)) := by
  have hv (x : Point 2) :
      Tendsto (fun a => latticePoint a (roundSite a x)) (𝓝[>] 0) (𝓝 x) :=
    sample_tendsto (x := ![x]) (p := sample ![x]) (fun _ ha => nearest _ ha) 0
  have hf := (hc.tendsto p).comp ((hv p.1).prodMk_nhds (hv p.2))
  obtain ⟨he, hp⟩ := ht p.2 hx A D hA htA hD htD
  rw [density, ← he]
  refine ((hp (fun a => roundSite a p.2) (hv p.2)).mul hf).congr fun a => ?_
  rw [pair_at_origin, step_eq]
  rfl

theorem pair_limit (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (hF : Controlled F) :
    (∀ a : ℝ, 0 < a → Summable (fun w => |table (latticeCovariance ν ℓ A D) F a w|)) ∧
    Integrable (density C A D F) volume ∧
    Tendsto (fun a : ℝ => ∑' w, table (latticeCovariance ν ℓ A D) F a w)
      (𝓝[>] 0) (𝓝 (∫ p, density C A D F p)) ∧
    Tendsto (fun a : ℝ => ∑' w, |table (latticeCovariance ν ℓ A D) F a w|)
      (𝓝[>] 0) (𝓝 (∫ p, |density C A D F p|)) :=
  joint_limit (decay ht hA htA hD htD) hF (tendsto_step ht hA htA hD htD hF.continuous)

end StressTensor.IsingIII.Covariance.Joint
end
