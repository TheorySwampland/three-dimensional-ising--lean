module

public import StressTensor.Contact.Prediction
import UniqueCFT.Lattice.Mixing.Parity
import UniqueCFT.Lattice.Signed.Proof

/-! The signed near-leg estimate for the actual critical state. The shell
prediction is multiplied by the nearest magnetic window *before* taking a
first absolute moment. The discarded leading magnetic term is exactly zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {L : Functional} {K : ℝ}
    {U V : Finset Site} {W H : SpinConfiguration → ℝ} {r R s : ℕ}

theorem prediction_charge_zero (hL : Magnetic ν L K) (hd : SignedDeterminant ν)
    (ℓ : ℝ × ℝ) (A : Tensor) (hu : ∀ i ∈ U, s ≤ latticeRadius i)
    (hW : SpinLocal U W) (hw : CubicScalar W) :
    L (fun σ => templatePrediction ν ℓ A s σ * W σ) = 0 := by
  obtain ⟨u,hr,ht⟩ := hL.cluster
  have hp := prediction_support ν ℓ A s (Nat.succ_pos s) (Nat.le_succ s)
  have hB := (template_cubic ℓ).local_contract A
  refine Eq.trans ?_ ((template_cubic ℓ).charge_zero hL hd hW hw A)
  refine tendsto_nhds_unique (ht _ _ (hp.product hW)) ((ht _ _ (hB.product hW)).congr' ?_)
  filter_upwards [hr.eventually (eventually_ge_atTop s)] with y hy
  simp only [ratio,mul_assoc]
  rw [prediction_transfer ν ℓ A s (T := U ∪ {y}) _ (hW.product (spin_local y))]
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hu _ hi
  rwa [Finset.mem_singleton.mp hi]

theorem prediction_mean_zero (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor)
    (hu : ∀ i ∈ U, s ≤ latticeRadius i) (hW : SpinLocal U W)
    (ho : ∀ σ, W (fun i => !(σ i)) = -W σ) :
    (∫ σ, templatePrediction ν ℓ A s σ * W σ ∂ν.val.toMeasure) = 0 := by
  rw [prediction_transfer ν ℓ A s hu hW]
  have h := (((template_cubic ℓ).local_contract A).product hW).integral_reversal ν
  simp only [tensor_even,ho,mul_neg,integral_neg] at h
  exact eq_zero_of_neg_eq h

/-- The geometric gain is uniform in the window, tensor polarization,
choice of stress units, and every finite exterior observable. -/
def SignedNear (ν : CriticalState) (b : ℕ) (C ζ : ℝ) : Prop :=
  ∀ r R s : ℕ, 0 < r → s ≤ r → b*r ≤ R →
  ∀ U V : Finset Site, (∀ i ∈ U, s ≤ latticeRadius i) → U ⊆ box r →
    (∀ i ∈ V, R ≤ latticeRadius i) →
  ∀ W H : SpinConfiguration → ℝ, SpinLocal U W → SpinLocal V H →
    CubicScalar W → (∀ σ, W (fun i => !(σ i)) = -W σ) →
  ∀ (ℓ : ℝ × ℝ) (A : Tensor),
    |∫ σ, contract (latticeTensor ℓ σ 0) A * W σ * H σ ∂ν.val.toMeasure| ≤
      C * ((r : ℝ)/R)^ζ * (arm ν R / arm ν r) *
        size ν (fun σ => templatePrediction ν ℓ A s σ * W σ) * size ν H

theorem signed_near (ν : CriticalState) :
    ∃ (b : ℕ) (C ζ : ℝ), 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧ SignedNear ν b C ζ := by
  obtain ⟨L,K,hL⟩ := exists_magnetic ν
  have hd := signedDeterminant ν
  obtain ⟨b,C,ζ,hb,hc,hζ,h⟩ := hL.principal hd
  refine ⟨b,C,ζ,hb,hc,hζ,?_⟩
  intro r R s hr hs hR U V hu hu' hv W H hW hH hw ho ℓ A
  have hp := prediction_support ν ℓ A s hr hs
  have he := h r R hr hR V hv _ H (hp.mul (hW.mono hu')) hH
  have hR' := hs.trans ((Nat.le_mul_of_pos_left r (by omega : 0 < b)).trans hR)
  have hext : ∀ i ∈ U ∪ V, s ≤ latticeRadius i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hu i hi
    exact hR'.trans (hv i hi)
  rw [prediction_charge_zero hL hd ℓ A hu hW hw, zero_mul, sub_zero] at he
  unfold spinCov at he
  rw [
    prediction_mean_zero ν ℓ A hu hW ho, zero_mul, sub_zero] at he
  simp only [mul_assoc] at he ⊢
  rw [prediction_transfer ν ℓ A s hext (hW.product hH)] at he
  exact he

end StressTensor.Contact
end
