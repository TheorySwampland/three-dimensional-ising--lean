module

public import StressTensor.Unit.Channel
public import StressTensor.Joint.Main
import UniqueCFT.Limit.Unit
import Mathlib.Tactic.Ring

/-! Norms of the two raw lattice forecasts in the moving units. A single
stress slot in the strong shell hypothesis already supplies the upper
estimate used when replacing the affine coefficient by its fixed value. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Channel

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Transfer
open StressTensor.Mirror
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ}
    {D : Joint.ShellData μ} {a : ℕ → ℝ} {ρ : ℝ}

theorem origin_norm (w : Realization ν p a μ) (n : ℕ) (ρ : ℝ)
    {F : SpinConfiguration → ℝ} (h : SpinLocal (Joint.stencil 0) F) :
    ‖Joint.pull w n ρ h‖ = ‖forecast ν h (ρ * (a n)⁻¹)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Joint.pull_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : rim (ρ * (a n)⁻¹) = shell 0 (Joint.layer ρ (a n)) := by
    rw [rim, Joint.layer, div_eq_mul_inv]
  refine integral_congr_ae ?_
  filter_upwards [Q_ae ν (ρ * (a n)⁻¹) h] with σ hσ
  rw [forecast, hσ, he, Real.inner_apply, sq]
  rfl

variable (j : Channel)

theorem origin_reading (ν : CriticalState) (u : ℝ × ℝ) (a : ℝ) :
    reading ν (Joint.stress_local u a 0 j.polarization) =
      (-(a⁻¹ ^ 3) / j.amount u) • reading ν j.support := by
  apply Lp.ext
  filter_upwards [reading_ae ν (Joint.stress_local u a 0 j.polarization), reading_ae ν j.support,
    Lp.coeFn_smul (-(a⁻¹ ^ 3) / j.amount u) (reading ν j.support)] with σ hx hy hz
  rw [hx, hz, Pi.smul_apply, hy, smul_eq_mul, Joint.stress, j.contraction]
  simp only [shiftReading, add_zero, inv_pow]
  ring

theorem pull_norm (w : Realization ν p a μ) (n : ℕ) (ρ : ℝ) (u : ℝ × ℝ) :
    ‖Joint.pull w n ρ (Joint.stress_local u (a n) 0 j.polarization)‖ =
      (a n)⁻¹ ^ 3 * ‖forecast ν j.support (ρ * (a n)⁻¹)‖ / |j.amount u| := by
  have hp := inv_pos.mpr (w.limit.1.1 n)
  rw [origin_norm, forecast, j.origin_reading, map_smul, norm_smul, Real.norm_eq_abs, abs_div,
    abs_neg, abs_of_pos (pow_pos hp _), div_mul_eq_mul_div]
  rfl

/-- This is a full real-radius assertion. In particular there is no
requirement to couple different choices of vanishing mesh to each other. -/
theorem forecast_limit (h : Joint.Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ => R ^ 3 * ‖forecast ν j.support (ρ * R)‖ / |j.amount (L R)|)
      atTop (𝓝 ‖D.stress 0 ρ j.polarization‖) := by
  have ht : Tendsto (fun a : ℝ =>
      a⁻¹ ^ 3 * ‖forecast ν j.support (ρ * a⁻¹)‖ / |j.amount (L a⁻¹)|)
      (𝓝[>] 0) (𝓝 ‖D.stress 0 ρ j.polarization‖) := by
    apply UniqueCFT.tendsto_of_vanishing_mesh
    intro a ha
    apply tendsto_of_subseq_tendsto
    intro s hs
    have hm : IsVanishingMesh (a ∘ s) := ⟨fun _ => ha.1 _, ha.2.comp hs⟩
    obtain ⟨t, _, ⟨w⟩⟩ := exists_realization (ν := ν) (hl.isSubsequentialScalingLimit hm)
    refine ⟨t, ?_⟩
    have hz : Tendsto (fun n => latticePoint ((a ∘ s ∘ t) n) 0) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simp [latticePoint]
    have hv := ((h w 0 (fun _ => 0) hz ρ hρ).1 j.polarization).norm
    rw [LinearIsometry.norm_map] at hv
    exact hv.congr fun n => j.pull_norm w n ρ _
  simpa only [Function.comp_def, inv_inv] using ht.comp tendsto_inv_atTop_nhdsGT_zero

theorem forecast_upper (h : Joint.Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hu : ∀ᶠ R in atTop, 0 < j.amount (L R)) :
    ∀ᶠ R : ℝ in atTop, R ^ 3 * ‖forecast ν j.support R‖ ≤
      (‖D.stress 0 1 j.polarization‖ + 1) * j.amount (L R) := by
  filter_upwards [hu, (j.forecast_limit h hl zero_lt_one).eventually_le_const (lt_add_one _)]
    with R hR he
  rw [one_mul, abs_of_pos hR] at he
  exact (div_le_iff₀ hR).mp he

/-- A spectral retention bound at just two physical radii yields retention
on every large shell, in the *same* lattice field units. -/
theorem forecast_retention (h : Joint.Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hρ : 0 < ρ) {α : ℝ} (h₁ : 0 < ‖D.stress 0 1 j.polarization‖)
    (h₂ : α * ‖D.stress 0 1 j.polarization‖ < ‖D.stress 0 ρ j.polarization‖) :
    ∀ᶠ R : ℝ in atTop, 0 < ‖forecast ν j.support R‖ ∧
      α * ‖forecast ν j.support R‖ ≤ ‖forecast ν j.support (ρ * R)‖ := by
  have ha := j.forecast_limit h hl zero_lt_one
  filter_upwards [eventually_gt_atTop 0, ha.eventually_const_lt h₁,
    (ha.const_mul α).eventually_lt (j.forecast_limit h hl hρ) h₂] with R hr hu he
  rw [one_mul] at hu he
  have hL : 0 < |j.amount (L R)| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h0 => ?_
    rw [← h0, div_zero] at hu
    exact hu.false
  have hp := (lt_div_iff₀ hL).mp hu
  rw [zero_mul] at hp
  rw [← mul_div_assoc, mul_left_comm α, div_lt_div_iff_of_pos_right hL] at he
  exact ⟨pos_of_mul_pos_right hp (pow_pos hr _).le,
    (lt_of_mul_lt_mul_left he (pow_pos hr _).le).le⟩

end StressTensor.Unit.Channel
end
