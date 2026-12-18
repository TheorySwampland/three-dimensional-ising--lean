module

public import StressTensor.Unit.Reconstruction
public import StressTensor.Unit.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From a comparison on one affine window per shear channel to the
single fixed lattice calibration. The uniform exterior bound for all
symmetric traceless matrices uses the same calibration and power. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror StressTensor.Contact
open StressTensor.Measurement (shear symmetricProbe)
open scoped Topology

/-- Power-small projection error on every traceless symmetric test. -/
def Approximation (ν : CriticalState) (P : Tensor → Cell) (ℓ : ℝ × ℝ) (τ : ℝ) : Prop :=
  ∀ A : Tensor, A.IsSymm → A.trace = 0 →
    ExteriorEstimate ((P A).exterior ν) (forecast ν ((template_cubic ℓ).local_contract A))
      (fun _ => 1) τ

/-- Output of the fixed-unit argument. Neither type of convergence uses
a rate assumption on the moving lattice moments. -/
structure Calibrated (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (K : MixedKernel) (P : Tensor → Cell) (τ : ℝ) (ℓ : ℝ × ℝ) : Prop where
  positive : 0 < ℓ.1 ∧ 0 < ℓ.2
  scale : Tendsto L atTop (𝓝 ℓ)
  power : 0 < τ
  moving : MovingLimit ν z ℓ K
  prediction : PredictionBound ν ℓ
  approximation : Approximation ν P ℓ τ

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {K : MixedKernel} {P : Tensor → Cell} {L : ℝ → ℝ × ℝ} {ℓ : ℝ × ℝ}
    {d f τ D F : ℝ}

/-- The measured units come from the input lattice limits. In particular
the same pair is obtained from any two implementations of the affine cells
satisfying these estimates with the same measured units. -/
theorem calibrated (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hu : ∀ᶠ R in atTop, 0 < (L R).1 ∧ 0 < (L R).2)
    (hx : MovingScaleLimit ν z L K) (h : Cell.Covariant P)
    (hd : (P shear).Estimate ν z K .bond d)
    (hf : (P (symmetricProbe 1)).Estimate ν z K .face f)
    (h₁ : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν Channel.bond.support t‖ ≤ D * (L t).1)
    (h₂ : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν Channel.face.support t‖ ≤ F * (L t).2) :
    ∃ ℓ, Calibrated ν z L K P (min d f) ℓ := by
  obtain ⟨a, ⟨ha, hA⟩, he⟩ := hd.fixed_exterior hl (hu.mono fun _ hR => hR.1) hx h₁
  obtain ⟨b, ⟨hb, hB⟩, hg⟩ := hf.fixed_exterior hl (hu.mono fun _ hR => hR.2) hx h₂
  have ht : Tendsto L atTop (𝓝 (a, b)) := hA.prodMk_nhds hB
  refine ⟨(a, b), ⟨ha, hb⟩, ht, lt_min hd.power hf.power, hx.fixed ⟨ha, hb⟩ ht, ?_, ?_⟩
  · exact prediction_of_scales _ ht.fst_nhds ht.snd_nhds h₁ h₂
  exact fun _ hs hz => h.matrix_estimate he hg hs hz

theorem Calibrated.smeared (h : Calibrated ν z L K P τ ℓ) {T : StressInsertion}
    (hw : SmearedScaleLimit ν z L T) : HasSmearedLimit ν z ℓ T :=
  hw.fixed h.positive h.scale

/-- With the strong single-slot shell limits the two forecast bounds
and the moving mixed limit all follow. The law η is in variance units
and may differ from the normalized magnetic witness μ. -/
theorem calibrated_of_strong {p : NormalizationTest} {η : FieldLaw} {W : Joint.ShellData η}
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hη : IsFullScalingLimit ν p η)
    (hu : ∀ᶠ R in atTop, 0 < (L R).1 ∧ 0 < (L R).2)
    (hs : Joint.Strong ν p η z L W) (hr : Joint.Represents W K)
    (h : Cell.Covariant P)
    (hd : (P shear).Estimate ν z K .bond d)
    (hf : (P (symmetricProbe 1)).Estimate ν z K .face f) :
    ∃ ℓ, Calibrated ν z L K P (min d f) ℓ := by
  have hx : MovingScaleLimit ν z L K := by
    intro k m x y hxy A u v hv hw
    obtain ⟨ρ, hp, ha⟩ := Joint.apart_mixed hxy
    rw [hr k m x y hxy A ρ hp ha]
    exact hs.moving hη hp ha A hv hw
  exact calibrated hl hu hx h hd hf
    (Channel.bond.forecast_upper hs hη (hu.mono fun _ hR => hR.1))
    (Channel.face.forecast_upper hs hη (hu.mono fun _ hR => hR.2))

theorem Calibrated.unique (h : Calibrated ν z L K P τ ℓ)
    {K' : MixedKernel} {P' : Tensor → Cell} {τ' : ℝ} {r : ℝ × ℝ}
    (hr : Calibrated ν z L K' P' τ' r) : ℓ = r :=
  tendsto_nhds_unique h.scale hr.scale

/-- Exact normalization of the prediction error in scaled units.
This applies even when the chosen odd width varies on a doubling interval. -/
theorem ExteriorEstimate.scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → ℝ → E} {Y : ℝ → E} {c S : ℝ → ℝ}
    (h : ExteriorEstimate X Y c τ) (hτ : 0 < τ) {ρ : ℝ} (hp : 0 < ρ)
    (hs : ∀ᶠ R in atTop, R ≤ S R ∧ S R ≤ 2 * R) :
    Tendsto (fun R => R ^ 3 * ‖X (S R) (ρ * R) - c (S R) • Y (ρ * R)‖) atTop (𝓝 0) := by
  obtain ⟨N, hN, he⟩ := h ρ hp
  have ht : Tendsto (fun R : ℝ => N * R ^ (-τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hτ).const_mul N
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 0] with R hr
    exact mul_nonneg (pow_nonneg hr.le _) (norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0, hs, he] with R hr hS hR
  refine (mul_le_mul_of_nonneg_left (hR _ hS.1 hS.2) (pow_nonneg hr.le 3)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_ofNat R 3, ← Real.rpow_add hr,
    show (3 : ℝ) + (-3 - τ) = -τ by ring]

theorem Calibrated.scaled_error (h : Calibrated ν z L K P τ ℓ) {A : Tensor}
    (hs : A.IsSymm) (hz : A.trace = 0) {ρ : ℝ} (hp : 0 < ρ) :
    Tendsto (fun R : ℝ => R ^ 3 * ‖(P A).exterior ν R (ρ * R) -
      forecast ν ((template_cubic ℓ).local_contract A) (ρ * R)‖) atTop (𝓝 0) := by
  simpa only [one_smul] using
    (h.approximation A hs hz).scaled (S := fun R => R) h.power hp
      ((eventually_ge_atTop 0).mono fun _ hr => ⟨le_rfl, by linarith only [hr]⟩)

end StressTensor.Unit
end
