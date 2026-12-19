module

public import StressTensor.IsingIII.Covariance.Joint.Bound
public import StressTensor.IsingIII.Covariance.Joint.Cell

/-! The integral of the nearest-site extension is the original double
lattice sum. The same identity holds for the absolute values. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {g : Site → ℝ} {F : Point 2 × Point 2 → ℝ} {a : ℝ}

theorem integral_step (ha : 0 < a) (hs : Summable (fun z => |table g F a z|)) :
    Integrable (step g F a) volume ∧
    (∫ p, step g F a p) = ∑' z, table g F a z := by
  obtain ⟨hi, he⟩ := integral_roundPair ha (table g F a) hs
  refine ⟨hi.div_const (a ^ 6), ?_⟩
  unfold step
  rw [integral_div, he, mul_div_cancel_left₀ _ (pow_pos ha 6).ne']

theorem integral_abs_step (ha : 0 < a) (hs : Summable (fun z => |table g F a z|)) :
    (∫ p, |step g F a p|) = ∑' z, |table g F a z| := by
  have he := (integral_roundPair ha (fun z => |table g F a z|) hs.abs).2
  simp only [step, abs_div, abs_of_pos (pow_pos ha 6)]
  rw [integral_div, he, mul_div_cancel_left₀ _ (pow_pos ha 6).ne']

end StressTensor.IsingIII.Covariance.Joint
end
