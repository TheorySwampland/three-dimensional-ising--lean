module

public import StressTensor.IsingIII.Covariance.Template.Virial.Main
public import StressTensor.IsingIII.Covariance.Template.Divergence.Main
public import StressTensor.IsingIII.Covariance.Template.Upper.Sum

/-! If the total effect of a single spin flip vanished identically, every
polarized self-pair of that reading would have sixth order averaged decay. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open UniqueCFT.Mixing (shiftReading spinCov)
open StressTensor.IsingIII.Fluctuation (toggle)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {A : Tensor}

/-- A local scalar observation of the tensor. -/
def reading (B : SpinConfiguration → Site → Tensor) (A : Tensor) (σ : SpinConfiguration) : ℝ :=
  contract (B σ 0) A

theorem shift_reading (hB : IsFixed ν B r) (A : Tensor) (x : Site) (σ : SpinConfiguration) :
    shiftReading x (reading B A) σ = contract (B σ x) A := by
  rw [shiftReading, reading, ← hB.translate, zero_add]

theorem pair_eq_cov (hB : IsFixed ν B r) (A D : Tensor) :
    pair ν B A D = fun x => spinCov ν (reading B A) (shiftReading x (reading B D)) := by
  funext x
  have hm : (∫ σ, reading B A σ ∂ν.val.toMeasure) = 0 := Upper.integral_contract_zero hB 0 A
  unfold spinCov
  erw [hm, zero_mul, sub_zero]
  simp only [shift_reading hB, pair, reading, contract_comm (B _ _)]

theorem order_of_no_change (hB : IsFixed ν B r)
    (hz : ∀ σ, (∑ x ∈ box r, (contract (B σ x) A - contract (B (toggle {0} σ) x) A)) = 0) :
    Virial.Order 2 (reading B A) := by
  refine Divergence.of_no_change (r := r) ?_ ?_ ?_ ?_
  · intro σ τ he
    exact congrArg (fun P => contract P A) (hB.locality 0 σ τ fun y hy => by
      simpa only [add_zero] using he y hy)
  · intro σ
    rw [reading, reading, hB.flip]
  · intro σ
    rw [reading, reading, hB.inversion]
  · simpa only [shift_reading hB] using hz

/-- Both endpoints contribute two powers in addition to the strict
two-ended spin mixing bound. -/
theorem decay_of_no_change (hB : IsFixed ν B r)
    (hz : ∀ σ, (∑ x ∈ box r, (contract (B σ x) A - contract (B (toggle {0} σ) x) A)) = 0) :
    Average.Decay 6 (pair ν B A A) := by
  have ho := order_of_no_change hB hz
  rw [pair_eq_cov hB]
  exact Virial.decay ν ho ho

end StressTensor.IsingIII.Covariance.Template
end
