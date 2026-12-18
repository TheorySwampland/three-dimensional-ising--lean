module

public import StressTensor.Unit.Shrink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the homogeneous one-ring prediction estimate back to the two
raw channels. This also makes the shrinking-radius bound available from
a fixed calibration, with no earlier variable-unit estimates in scope. -/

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

theorem forecast_square (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor)
    {t : ℝ} (ht : 1 ≤ t) :
    ‖forecast ν ((template_cubic ℓ).local_contract A) t‖ ^ 2 =
      ∫ σ, templatePrediction ν ℓ A (⌊t⌋₊ + 1) σ ^ 2 ∂ν.val.toMeasure := by
  have hp : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hh : ¬ ⌊t⌋₊ + 1 ≤ 1 := by omega
  have hr := prediction_record ν ℓ A (⌊t⌋₊ + 1)
  have he : forecast ν ((template_cubic ℓ).local_contract A) t = reading ν hr := by
    apply Lp.ext
    refine (Q_ae ν t ((template_cubic ℓ).local_contract A)).trans ?_
    refine EventuallyEq.trans ?_ (reading_ae ν hr).symm
    exact Eventually.of_forall fun σ => by rw [templatePrediction, ite_eq_right hh]; rfl
  rw [he, reading_norm_sq]

theorem forecast_of_prediction (h : PredictionBound ν ℓ) (A : Tensor)
    (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      t ^ 3 * ‖forecast ν ((template_cubic ℓ).local_contract A) t‖ ≤ B := by
  obtain ⟨C, hc, hp⟩ := h
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun t ht => ?_⟩
  let n := ⌊t⌋₊ + 1
  have htn : t ≤ (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
  have hn := ht.trans htn
  have hnp := zero_lt_one.trans_le hn
  have hu := hp n 1 zero_le_one A ha
  rw [one_pow, mul_one, max_eq_right hn, ← forecast_square ν ℓ A ht] at hu
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, ← pow_mul, Real.sq_sqrt hc.le]
  have hs := (le_div_iff₀' (by positivity : 0 < (n : ℝ) ^ 6)).mp hu
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans ht) htn 6) (sq_nonneg _)).trans hs

theorem Channel.forecast_template (ν : CriticalState) (ℓ : ℝ × ℝ) (j : Channel)
    (t : ℝ) :
    forecast ν ((template_cubic ℓ).local_contract j.polarization) t =
      (-1 / j.amount ℓ) • forecast ν j.support t := by
  have he : reading ν ((template_cubic ℓ).local_contract j.polarization) =
      (-1 / j.amount ℓ) • reading ν j.support := by
    apply Lp.ext
    filter_upwards [reading_ae ν ((template_cubic ℓ).local_contract j.polarization),
      reading_ae ν j.support, Lp.coeFn_smul (-1 / j.amount ℓ) (reading ν j.support)]
      with σ ht' hr hs
    rw [ht', hs, Pi.smul_apply, smul_eq_mul, hr, contract_comm, j.contraction]
    simp only [UniqueCFT.Mixing.shiftReading, add_zero]
    ring
  rw [forecast, he, map_smul]
  rfl

theorem Channel.unscale_ne (j : Channel) (hp : j.amount ℓ ≠ 0)
    (h : PredictionBound ν ℓ) :
    ∃ b : ℝ, ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν j.support t‖ ≤ b := by
  have hh : ∀ i k, |j.polarization i k| ≤ 1 := by
    intro i k
    cases j <;> fin_cases i <;> fin_cases k <;>
      norm_num [polarization, shear, symmetricProbe, Matrix.single_apply]
  obtain ⟨B, _, hb⟩ := forecast_of_prediction h _ hh
  refine ⟨B * |j.amount ℓ|, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have he := hb t ht
  rw [forecast_template, norm_smul, Real.norm_eq_abs, abs_div,
    abs_neg, abs_one, one_div, inv_mul_eq_div, ← mul_div_assoc] at he
  exact (div_le_iff₀ (abs_pos.mpr hp)).mp he

theorem Channel.unscale (j : Channel) (hp : 0 < j.amount ℓ)
    (h : PredictionBound ν ℓ) :
    ∃ b : ℝ, ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν j.support t‖ ≤ b :=
  j.unscale_ne hp.ne' h

/-- The scale is the one already fixed on the whole mixed field, while
the error remains uniform for every t above the input radius. -/
theorem Calibrated.shrinking (h : Calibrated ν z L K P u ℓ) (j : Channel)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hr : Regime l ω δ τ)
    (hp : (P j.polarization).Size ν l ω)
    (hm : (P j.polarization).MirrorFit ν j δ)
    (hw : ∃ w : PolarizedWindow K j.polarization, (P j.polarization).Response ν z w τ) :
    Shrinking ν (P j.polarization) j (j.amount ℓ) l δ τ := by
  have he : 0 < j.amount ℓ := by
    cases j
    · exact h.positive.1
    · exact h.positive.2
  obtain ⟨_, hb⟩ := j.unscale he h.prediction
  exact hp.shrinking (L := fun _ => ℓ) hr hm hl (Eventually.of_forall fun _ => he)
    h.moving hw tendsto_const_nhds hb

end StressTensor.Unit
end
