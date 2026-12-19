module

public import StressTensor.IsingIII.Covariance.Template.Main
public import StressTensor.Conservation.Polarization
import StressTensor.IsingIII.Covariance.Template.Upper.Decay
import StressTensor.Template

/-! Smooth compact tests with arbitrary matrix values. Only the symmetric
traceless component contributes at any mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open scoped ContDiff
open ProbabilityTheory (variance)
open StressTensor.Conservation (stf stf_symm stf_trace)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {C : ℝ} {H : Point 2 → Tensor}

theorem projected_test (hc : HasCompactSupport H)
    (hh : ∀ i j, ContDiff ℝ ∞ (fun x => H x i j)) : IsTensorTest (stf ∘ H) := by
  refine ⟨hc.comp_left (g := stf) (by simp [stf]), fun _ => stf_symm _, ?_⟩
  intro i j
  have ht : ContDiff ℝ ∞ (fun x => (H x).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact ContDiff.sum fun k _ => hh k k
  simp only [Function.comp_apply, stf, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  exact (contDiff_const.mul ((hh i j).add (hh j i))).add
    ((ht.div_const 3).neg.mul contDiff_const)

theorem projected_shear (hs : ∃ u, stf (H u) ≠ 0) : HasShear (stf ∘ H) := by
  obtain ⟨u, hu⟩ := hs
  exact ⟨u, by simpa only [Function.comp_apply, stf_trace, zero_div, zero_smul] using hu⟩

/-- The observable is unchanged by projection, even before taking limits. -/
theorem templateSum_projected (hB : IsFixed ν B r) (H : Point 2 → Tensor) :
    templateSum B (stf ∘ H) = templateSum B H := by
  funext a σ
  simp only [templateSum, Function.comp_apply, contract_comm (B _ _), Upper.contract_stf hB]

theorem templateSum_zero (hB : IsFixed ν B r) (hs : ∀ u, stf (H u) = 0) :
    templateSum B H = 0 := by
  rw [← templateSum_projected hB]
  funext a σ
  simp [templateSum, hs, contract]

/-- The volume bounds and the interval estimate apply to any smooth
compact matrix test with nonzero symmetric traceless part somewhere. -/
theorem fluctuation_of_stf (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hc : HasCompactSupport H) (hh : ∀ i j, ContDiff ℝ ∞ (fun x => H x i j))
    (hs : ∃ u, stf (H u) ≠ 0) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ variance (templateSum B H a) ν.val.toMeasure ∧
      variance (templateSum B H a) ν.val.toMeasure ≤ M / a ^ 3 ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |templateSum B H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  have h := fluctuation hB hm hC (projected_test hc hh) (projected_shear hs)
  rwa [templateSum_projected hB] at h

end StressTensor.IsingIII.Covariance.Template
end
