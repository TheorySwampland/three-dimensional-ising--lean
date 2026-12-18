module

public import StressTensor.Assembly
public import StressTensor.Joint.Spin
public import StressTensor.Joint.Fusion
public import StressTensor.Unit.Main
import StressTensor.Contact.Main
import StressTensor.Pointwise.Main

/-! From single-shell data to the original two-parameter uniqueness
problem. The proof fixes the same insertion at all arities by its
outer integrals. It does not assume joint reflection positivity,
regularity, conservation, a stress amplitude or any Ward identity. -/

@[expose] public section
namespace StressTensor

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {z : ℝ → NormalizationFactor}
    {μ η : FieldLaw} {R : WightmanFamily 2} {Δ c τ : ℝ} {ℓ : ℝ × ℝ}
    {L : ℝ → ℝ × ℝ} {P : Tensor → Unit.Cell} {K : MixedKernel}
    {D : Joint.ShellData η}

/-- No sign requirement on the candidate lattice coefficients. This
intermediate form allows their signs to be fixed by separate readings. -/
theorem signed_realization (h : IsMagneticCFTLimit ν z μ R Δ)
    (hm : MovingLimit ν z ℓ K) (hb : Contact.PredictionBound ν ℓ)
    (hw : Ward.IsLatticeBalance ν z Δ ℓ) (hc : c ≠ 0) (hf : Primary.Fusion Δ K c) :
    ∃ C : ℝ, 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ (Agreement.insertion K) C := by
  have hs := (Contact.realize h hm.separated hb).1
  have hp := primary_of_fusion h hm hb hc hf
  exact stress_of_limits h (T := Agreement.insertion K) hm hs ((Ward.ward_iff_balance h.1 hs).mpr hw)
    (Pointwise.smooth hm hp) hp

theorem realization (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hm : MovingLimit ν z ℓ K) (hb : Contact.PredictionBound ν ℓ)
    (hw : Ward.IsLatticeBalance ν z Δ ℓ) (hc : c ≠ 0) (hf : Primary.Fusion Δ K c) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C :=
  realization_of_estimates h hℓ hm hb (Contact.dyadic h hb) hw hc hf

theorem realization_of_shells (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hs : IsScaleCovariant η Δ)
    (hd : Joint.Strong ν p η z L D) (hk : Joint.Represents D K)
    (hu : Unit.Calibrated ν z L K P τ ℓ)
    (hw : Ward.IsLatticeBalance ν z Δ ℓ) (hc : c ≠ 0) (hf : Joint.ShellFusion D Δ c) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C :=
  realization h hu.positive hu.moving hu.prediction hw hc (hd.fusion hl hs hk hf)

/-- With the magnetic family supplied by the witness, the stress slot
alone must be transported to the lattice. The tests for fixed calibration
and displacement may use the resulting kernel. -/
theorem realization_of_transport (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hs : IsScaleCovariant η Δ)
    (hv : Joint.MagneticFamily ν p η z D.magnetic) (ht : Joint.StressAt ν p η L D.stress)
    (hc : c ≠ 0) (hf : Joint.ShellFusion D Δ c)
    (hu : ∀ K : MixedKernel, Unit.MovingScaleLimit ν z L K → Joint.Represents D K →
      ∃ (P : Tensor → Unit.Cell) (τ : ℝ) (r : ℝ × ℝ), Unit.Calibrated ν z L K P τ r ∧
        Ward.IsLatticeBalance ν z Δ r) :
    ∃! r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ r T C := by
  have hd : Joint.Strong ν p η z L D := Joint.strong_of_stress (D := D) ht hv
  obtain ⟨K, hm, hk⟩ := hd.exists_kernel hl
  obtain ⟨_,_,_, hr, hw⟩ := hu K hm hk
  exact realization_of_shells h hl hs hd hk hr hw hc hf

end StressTensor
