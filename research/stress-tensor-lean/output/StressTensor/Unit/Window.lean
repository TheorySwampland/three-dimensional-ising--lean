module

public import StressTensor.Unit.Magnetic
public import StressTensor.Unit.Exterior
public import StressTensor.Unit.Probe
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedSusceptibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From a one-site exterior prediction to the full lattice sum in a
fixed test window. Every testing function here is a spin cylinder at
fixed mesh. The cell count exactly offsets three powers of R. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing StressTensor.Mirror
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius box_card_cast mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {m : ℕ} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {ρ : RealTest} {f : Fin m → RealTest} {R t b : ℝ} {S U T : Finset Site}
    {F Z G : SpinConfiguration → ℝ}

theorem pair_inner (ν : CriticalState) (hF : SpinLocal S F) (hG : SpinLocal T G)
    (hs : Inside t S) (x : Site) (ht : ∀ i ∈ translate (-x) T, ⌊t⌋₊ < latticeRadius i) :
    ⟪forecast ν hF t, reading ν (hG.shift (-x))⟫ =
      ∫ σ, shiftReading x F σ * G σ ∂ν.val.toMeasure := by
  have hh := hG.shift (-x)
  calc
    _ = ∫ σ, Q ν t (reading ν hF) σ * shiftReading (-x) G σ ∂ν.val.toMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [reading_ae ν hh] with σ hσ
      rw [hσ, Real.inner_apply]
      rfl
    _ = ∫ σ, F σ * shiftReading (-x) G σ ∂ν.val.toMeasure := Q_pair ν hF hh hs ht
    _ = _ := by
      simpa only [shiftReading, neg_add_cancel,
        add_assoc, add_zero] using ((hF.product hh).integral_translate ν x).symm

theorem pair_error (ν : CriticalState) (hF : SpinLocal S F) (hZ : SpinLocal U Z)
    (hG : SpinLocal T G) (hs : Inside t S) (hu : Inside t U) (x : Site)
    (ht : ∀ i ∈ translate (-x) T, ⌊t⌋₊ < latticeRadius i) (d : ℝ) :
    |(∫ σ, shiftReading x F σ * G σ ∂ν.val.toMeasure) -
        d * (∫ σ, shiftReading x Z σ * G σ ∂ν.val.toMeasure)| ≤
      ‖forecast ν hF t - d • forecast ν hZ t‖ * ‖reading ν hG‖ := by
  rw [← pair_inner ν hF hG hs x ht, ← pair_inner ν hZ hG hu x ht,
    ← real_inner_smul_left, ← inner_sub_left, ← shifted_norm hG (-x)]
  exact abs_real_inner_le_norm _ _

theorem window_count (ρ : RealTest) (hR : 1 ≤ R) :
    (∑ x ∈ box ⌊R⌋₊, |ρ (latticePoint R⁻¹ x)|) ≤
      (27 * ‖ρ.toBoundedContinuousFunction‖) * R ^ 3 := by
  have hp := zero_le_one.trans hR
  have hc : ((box ⌊R⌋₊).card : ℝ) ≤ (3 * R) ^ 3 := by
    have he : ((box ⌊R⌋₊).card : ℝ) = (2 * (⌊R⌋₊ : ℝ) + 1) ^ 3 := box_card_cast _
    rw [he]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hR, Nat.floor_le hp]) 3
  calc
    _ ≤ ∑ _ ∈ box ⌊R⌋₊, ‖ρ.toBoundedContinuousFunction‖ := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Real.norm_eq_abs]
      exact ρ.toBoundedContinuousFunction.norm_coe_le_norm _
    _ = ((box ⌊R⌋₊).card : ℝ) * ‖ρ.toBoundedContinuousFunction‖ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * R) ^ 3 * ‖ρ.toBoundedContinuousFunction‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = _ := by ring

theorem window_error (hR : 1 ≤ R) (hi : ∀ u ∈ tsupport (ρ : Point 2 → ℝ), ‖u‖ < 1 / 8)
    (hf : IsCompactFamily f) (ho : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖)
    (hb : 0 ≤ b) (hm : (∫ σ, magnetic z f R σ ^ 2 ∂ν.val.toMeasure) ≤ b ^ 2)
    (hF : SpinLocal S F) (hZ : SpinLocal U Z)
    (hs : Inside (1 / 4 * R) S) (hu : Inside (1 / 4 * R) U) {d N τ : ℝ}
    (hN : 0 ≤ N)
    (he : ‖forecast ν hF (1 / 4 * R) - d • forecast ν hZ (1 / 4 * R)‖ ≤ N * R ^ (-3 - τ)) :
    |window ν z ρ f R F - d * window ν z ρ f R Z| ≤
      (27 * ‖ρ.toBoundedContinuousFunction‖ * N * b) * R ^ (-τ) := by
  have hp := zero_lt_one.trans_le hR
  obtain ⟨T, hG, ht⟩ := magnetic_outer z hp hf ho
  have hnorm : ‖reading ν hG‖ ≤ b := by
    apply le_of_sq_le_sq _ hb
    rwa [reading_norm_sq]
  rw [window, window, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let D := N * R ^ (-3 - τ) * b
  have hd : 0 ≤ D := by unfold D; positivity
  refine (le_trans (b := ∑ x ∈ box ⌊R⌋₊, |ρ (latticePoint R⁻¹ x)| * D) ?_ ?_)
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm d, ← mul_sub, abs_mul]
    by_cases hx : ρ (latticePoint R⁻¹ x) = 0
    · rw [hx, abs_zero, zero_mul, zero_mul]
    have hT : ∀ y ∈ translate (-x) T, ⌊(1 / 4 : ℝ) * R⌋₊ < latticeRadius y := by
      rw [one_div, inv_mul_eq_div]
      exact translated_outer hp (hi _ (subset_tsupport _ hx)) ht
    refine mul_le_mul_of_nonneg_left ((pair_error ν hF hZ hG hs hu x hT d).trans ?_)
      (abs_nonneg _)
    exact mul_le_mul he hnorm (norm_nonneg _) (by positivity)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (window_count ρ hR) hd).trans_eq ?_
  have hr : R ^ 3 * R ^ (-3 - τ) = R ^ (-τ) := by
    rw [← Real.rpow_ofNat R 3, ← Real.rpow_add hp, show (3 : ℝ) + (-3 - τ) = -τ by ring]
  unfold D
  rw [← hr]
  ring

theorem comparison_of_exterior {A : ℝ → SpinConfiguration → ℝ} {V : ℝ → Finset Site}
    {c : ℝ → ℝ} {τ M : ℝ}
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hi : ∀ u ∈ tsupport (ρ : Point 2 → ℝ), ‖u‖ < 1 / 8)
    (hf : IsCompactFamily f) (ho : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖)
    (hA : ∀ S, SpinLocal (V S) (A S)) (hZ : SpinLocal U Z)
    (hs : ∀ᶠ S : ℝ in atTop, Inside (1 / 8 * S) (V S))
    (hu : Inside 1 U)
    (he : ExteriorEstimate (fun S => forecast ν (hA S)) (forecast ν hZ) c τ)
    (hM : 0 ≤ M)
    (hc : ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2 * R →
      |window ν z ρ f R (A S) - window ν z ρ f R (A R)| ≤ M * R ^ (-τ)) :
    ∃ N, Comparison (fun R S => window ν z ρ f R (A S))
      (fun R => window ν z ρ f R Z) c τ M N := by
  obtain ⟨N, hN, hstep⟩ := he (1 / 4) (by norm_num)
  obtain ⟨B, hB, hb⟩ := magnetic_bounded hl f
  obtain ⟨s, hs⟩ := eventually_atTop.mp hs
  refine ⟨27 * ‖ρ.toBoundedContinuousFunction‖ * N * B, hM, by positivity, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using hc
  filter_upwards [hstep, hb, eventually_ge_atTop s, eventually_ge_atTop 4]
    with R hR hm hr h₄ S hRS hS
  rw [Real.norm_eq_abs]
  exact window_error (by linarith only [h₄]) hi hf ho hB.le hm (hA S) hZ
    ((hs S (hr.trans hRS)).mono (by linarith only [hS])) (hu.mono (by linarith only [h₄]))
    hN (hR S hRS hS)

end StressTensor.Unit
end
