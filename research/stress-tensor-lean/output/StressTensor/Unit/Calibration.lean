module

public import StressTensor.Unit.Witness
public import StressTensor.Unit.Projection
import Mathlib.Tactic.Linarith

/-! A fixed, nonvanishing signed pair can be used in all of the lattice
and continuum tests before invoking the sign of a magnetic three-point
function. Only a final positivity argument remains for the units. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror StressTensor.Contact
open StressTensor.Measurement (shear symmetricProbe)
open scoped Topology

structure CalibratedSigned (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (L : ℝ → ℝ × ℝ) (K : MixedKernel) (P : Tensor → Cell) (τ : ℝ) (ℓ : ℝ × ℝ) : Prop where
  nonzero : ℓ.1 ≠ 0 ∧ ℓ.2 ≠ 0
  scale : Tendsto L atTop (𝓝 ℓ)
  power : 0 < τ
  moving : MovingLimit ν z ℓ K
  prediction : PredictionBound ν ℓ
  approximation : Approximation ν P ℓ τ

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {K : MixedKernel} {P : Tensor → Cell} {L : ℝ → ℝ × ℝ} {ℓ : ℝ × ℝ}
    {d f τ : ℝ} {p : NormalizationTest} {W : Joint.ShellData η}

theorem CalibratedSigned.positive (h : CalibratedSigned ν z L K P τ ℓ)
    (hp : 0 < ℓ.1 ∧ 0 < ℓ.2) : Calibrated ν z L K P τ ℓ :=
  ⟨hp,h.scale,h.power,h.moving,h.prediction,h.approximation⟩

theorem CalibratedSigned.smeared (h : CalibratedSigned ν z L K P τ ℓ) {T : StressInsertion}
    (hw : SmearedScaleLimit ν z L T) : HasSmearedLimit ν z ℓ T :=
  hw.fixed_ne h.nonzero h.scale

theorem CalibratedSigned.projected_error (h : CalibratedSigned ν z L K P τ ℓ)
    (hc : Cell.Covariant P) {A : Tensor} (hs : A.IsSymm) {ρ : ℝ} (hp : 0 < ρ) :
    Tendsto (fun R : ℝ => R ^ 3 * ‖(P A).exterior ν R (ρ * R) -
      (A.trace / 3) • (P 1).exterior ν R (ρ * R) -
      forecast ν ((template_cubic ℓ).local_contract A) (ρ * R)‖) atTop (𝓝 0) := by
  simpa only [one_smul] using (h.approximation.project hc hs).scaled
    (S := fun R => R) h.power hp
    ((eventually_ge_atTop 0).mono fun _ hr => ⟨le_rfl, by linarith only [hr]⟩)

theorem Channel.bound_of_signed (j : Channel)
    (hs : Joint.Strong ν p η z L W) (hf : IsFullScalingLimit ν p η)
    {u : ℝ} (hu : u ≠ 0) (hl : Tendsto (fun t => j.amount (L t)) atTop (𝓝 u)) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν j.support t‖ ≤ C := by
  have ht := (j.forecast_limit hs hf zero_lt_one).mul hl.abs
  refine ⟨‖W.stress 0 1 j.polarization‖ * |u| + 1, ?_⟩
  filter_upwards [ht.eventually_le_const (lt_add_one _), hl.eventually_ne hu] with t h he
  rwa [one_mul, div_mul_cancel₀ _ (abs_ne_zero.mpr he)] at h

theorem moving_of_strong (hη : IsFullScalingLimit ν p η)
    (hs : Joint.Strong ν p η z L W) (hr : Joint.Represents W K) :
    MovingScaleLimit ν z L K := by
  intro k m x y hxy A u v hu hv
  obtain ⟨ρ, hρ, ha⟩ := Joint.apart_mixed hxy
  rw [hr _ _ _ _ hxy _ ρ hρ ha]
  exact hs.moving hη hρ ha A hu hv

theorem calibrated_signed (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hη : IsFullScalingLimit ν p η) (hs : Joint.Strong ν p η z L W)
    (hr : Joint.Represents W K) (hc : Cell.Covariant P)
    (hd : (P shear).SignedEstimate ν z L .bond d)
    (hf : (P (symmetricProbe 1)).SignedEstimate ν z L .face f) :
    ∃ ℓ, CalibratedSigned ν z L K P (min d f) ℓ := by
  obtain ⟨_, a, he, hA⟩ := hd.fixed hl
  obtain ⟨_, b, hg, hB⟩ := hf.fixed hl
  have ht : Tendsto L atTop (𝓝 (a, b)) := hA.scale.prodMk_nhds hB.scale
  have hu : a ≠ 0 ∧ b ≠ 0 := ⟨hA.nonzero,hB.nonzero⟩
  obtain ⟨_, h₁⟩ := Channel.bond.bound_of_signed hs hη hu.1 hA.scale
  obtain ⟨_, h₂⟩ := Channel.face.bound_of_signed hs hη hu.2 hB.scale
  refine ⟨(a, b), hu, ht, lt_min hd.power hf.power,
    (moving_of_strong hη hs hr).fixed_ne hu ht, ?_, ?_⟩
  · exact prediction_of_channels _ (cubic_decay_of_Q _ h₁) (cubic_decay_of_Q _ h₂)
  exact fun _ hsym htrace => hc.matrix_estimate (he.of_rate hd.power hA.rate h₁)
    (hg.of_rate hf.power hB.rate h₂) hsym htrace

theorem calibrated_signed_of_estimate (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hη : IsFullScalingLimit ν p η) (hs : Joint.Strong ν p η z L W)
    (hr : Joint.Represents W K) (hc : Cell.Covariant P)
    (hd : (P shear).Estimate ν z K .bond d)
    (hf : (P (symmetricProbe 1)).Estimate ν z K .face f) :
    ∃ ℓ, CalibratedSigned ν z L K P (min d f) ℓ := by
  have hm := moving_of_strong hη hs hr
  exact calibrated_signed hl hη hs hr hc (hd.signed hm) (hf.signed hm)

end StressTensor.Unit
end
