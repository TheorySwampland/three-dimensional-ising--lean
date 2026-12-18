module

public import StressTensor.Unit.Calibration
public import StressTensor.Unit.ShellBound
import Mathlib.Tactic.Linarith

/-! Shrinking-radius estimates before determining either sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror StressTensor.Contact StressTensor.Measurement
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {K : MixedKernel}
    {P : Tensor → Cell} {l ω δ τ u : ℝ} {L : ℝ → ℝ × ℝ} {ℓ : ℝ × ℝ}

theorem CalibratedSigned.scaled_error (h : CalibratedSigned ν z L K P τ ℓ) {A : Tensor}
    (hs : A.IsSymm) (hz : A.trace = 0) {ρ : ℝ} (hp : 0 < ρ) :
    Tendsto (fun R : ℝ => R ^ 3 * ‖(P A).exterior ν R (ρ * R) -
      forecast ν ((template_cubic ℓ).local_contract A) (ρ * R)‖) atTop (𝓝 0) := by
  simpa only [one_smul] using
    (h.approximation A hs hz).scaled (S := fun R => R) h.power hp
      ((eventually_ge_atTop 0).mono fun _ hr => ⟨le_rfl, by linarith only [hr]⟩)

theorem CalibratedSigned.amount_ne (h : CalibratedSigned ν z L K P u ℓ) (j : Channel) :
    j.amount ℓ ≠ 0 := by
  cases j
  · exact h.nonzero.1
  exact h.nonzero.2

theorem CalibratedSigned.shrinking_of_witness (h : CalibratedSigned ν z L K P u ℓ) (j : Channel)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hr : Regime l ω δ τ)
    (hp : (P j.polarization).Size ν l ω)
    (hm : (P j.polarization).MirrorFit ν j δ)
    (w : (P j.polarization).Witness ν z L j τ) :
    Shrinking ν (P j.polarization) j (j.amount ℓ) l δ τ := by
  obtain ⟨_, hb⟩ := j.unscale_ne (h.amount_ne j) h.prediction
  exact hp.shrinking_of_witness hr hm hl w h.scale hb

theorem CalibratedSigned.shrinking (h : CalibratedSigned ν z L K P u ℓ) (j : Channel)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hr : Regime l ω δ τ)
    (hp : (P j.polarization).Size ν l ω)
    (hm : (P j.polarization).MirrorFit ν j δ)
    (hw : ∃ w : PolarizedWindow K j.polarization, (P j.polarization).Response ν z w τ) :
    Shrinking ν (P j.polarization) j (j.amount ℓ) l δ τ := by
  obtain ⟨_, hb⟩ := j.unscale_ne (h.amount_ne j) h.prediction
  obtain ⟨_, hw⟩ := hw
  have hx : MovingScaleLimit ν z (fun _ => ℓ) K := h.moving
  exact hp.shrinking_of_witness hr hm hl (hw.witness hx) tendsto_const_nhds hb

end StressTensor.Unit
end
