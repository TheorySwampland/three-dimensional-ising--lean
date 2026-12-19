module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import StressTensor.IsingIII.Score.Power.Norm
import StressTensor.IsingIII.Score.Power.Entropy
import StressTensor.IsingIII.Score.Entropy.Main

/-! The entropy obstruction implies the finite-power obstruction,
including divergence of the actual Lᵠ norms. Monotonicity on probability
spaces includes the essential supremum as an endpoint. -/

@[expose] public section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open scoped ENNReal

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}

private theorem finite_exponent {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ p : ℝ, 1 < p ∧ ENNReal.ofReal p ≤ q := by
  by_cases hq' : q = ∞
  · exact ⟨2, one_lt_two, hq' ▸ le_top⟩
  refine ⟨q.toReal, ?_, (ENNReal.ofReal_toReal hq').le⟩
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq').mpr hq

/-- This covers all real powers greater than one, as well as essentially
bounded representatives. -/
theorem no_lp_score (h : IsMagneticCFTLimit ν z μ R Δ)
    (hv : IsCompactFamily v) (hn : v ≠ 0) {q : ℝ≥0∞} (hq : 1 < q) :
    ¬ ∃ Y : TemperedField → ℝ, MemLp Y q μ.toMeasure ∧
      (∫ φ, Y φ ∂μ.toMeasure) = 0 ∧
      ∀ f g : RealTest, IsCompactFamily ![f, g] →
        (∫ φ, Y φ * (φ f * φ g) ∂μ.toMeasure) = response μ Δ v f g := by
  rintro ⟨Y, hY, h0, hw⟩
  obtain ⟨_, hp, hpq⟩ := finite_exponent hq
  obtain ⟨hi, he⟩ := entropy_of_power hp (hY.mono_exponent hpq)
  exact Entropy.no_integrable_score ν z μ R Δ h v hv hn ⟨Y, hi, he, h0, hw⟩

/-- The absolute moment of each fixed real order above one tends to infinity. -/
theorem tendsto_score_power (h : IsMagneticCFTLimit ν z μ R Δ)
    (hv : IsCompactFamily v) (hn : v ≠ 0) {q : ℝ} (hq : 1 < q)
    (Y : ℝ → SpinConfiguration → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), MemLp (Y a) (ENNReal.ofReal q) ν.val.toMeasure ∧
      (∫ σ, Y a σ ∂ν.val.toMeasure) = 0)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Y a σ * (((z a : ℝ) * rawMagnetization a σ f) *
        ((z a : ℝ) * rawMagnetization a σ g)) ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    Tendsto (fun a => ∫ σ, |Y a σ| ^ q ∂ν.val.toMeasure) (𝓝[>] 0) atTop := by
  apply power_diverges_of_entropy hq Y (hY.mono fun _ hy => hy.1)
  apply Entropy.tendsto_score_entropy ν z μ R Δ h v hv hn Y _ hw
  filter_upwards [hY] with a ha
  obtain ⟨hi, he⟩ := entropy_of_power hq ha.1
  exact ⟨hi, he, ha.2⟩

/-- The real norm itself diverges, even at the essential supremum
endpoint. Only the mixed pair limits are imposed on the lattice variables. -/
theorem tendsto_score_norm (h : IsMagneticCFTLimit ν z μ R Δ)
    (hv : IsCompactFamily v) (hn : v ≠ 0) {q : ℝ≥0∞} (hq : 1 < q)
    (Y : ℝ → SpinConfiguration → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), MemLp (Y a) q ν.val.toMeasure ∧
      (∫ σ, Y a σ ∂ν.val.toMeasure) = 0)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Y a σ * (((z a : ℝ) * rawMagnetization a σ f) *
        ((z a : ℝ) * rawMagnetization a σ g)) ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    Tendsto (fun a => lpNorm (Y a) q ν.val.toMeasure) (𝓝[>] 0) atTop := by
  obtain ⟨p, hp, hpq⟩ := finite_exponent hq
  have hp' := zero_lt_one.trans hp
  have ht := tendsto_score_power h hv hn hp Y
    (hY.mono fun _ ha => ⟨ha.1.mono_exponent hpq, ha.2⟩) hw
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (inv_pos.mpr hp')).comp ht)
  filter_upwards [hY] with a ha
  have he : lpNorm (Y a) (ENNReal.ofReal p) ν.val.toMeasure ≤ lpNorm (Y a) q ν.val.toMeasure :=
    ENNReal.toReal_mono ha.1.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)
  rw [real_lpNorm hp' ha.1.aestronglyMeasurable] at he
  exact he

end StressTensor.IsingIII.Score
