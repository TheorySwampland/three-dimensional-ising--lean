module

public import StressTensor.IsingIII.Score.Entropy.Small
public import StressTensor.IsingIII.Score.Power.Small
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Norms of the same centered magnetic averages used for the entropy
argument. Eventual membership in the relevant Lᵖ space is part of the
conclusion, so a zero norm cannot come from a nonintegrable test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory
open scoped Topology

variable {ι Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {l : Filter ι}

theorem real_lpNorm {P : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hP : AEStronglyMeasurable P ρ) :
    lpNorm P (ENNReal.ofReal p) ρ = (∫ ω, |P ω| ^ p ∂ρ) ^ p⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]

theorem lpNorm_zero_of_exponential {P : ι → Ω → ℝ} (hm : ∀ᶠ i in l, Measurable (P i))
    {p : ℝ} (hp : 1 ≤ p) (he : ∀ t : ℝ, 0 < t → ∀ᶠ i in l,
      Integrable (fun ω => Real.exp (t * |P i ω|)) ρ ∧
        (∫ ω, Real.exp (t * |P i ω|) ∂ρ) ≤ 2) :
    (∀ᶠ i in l, MemLp (P i) (ENNReal.ofReal p) ρ) ∧
    Tendsto (fun i => lpNorm (P i) (ENNReal.ofReal p) ρ) l (𝓝 0) := by
  have hp' := zero_lt_one.trans_le hp
  constructor
  · filter_upwards [hm, he 1 one_pos] with i hi hi'
    rw [← integrable_norm_rpow_iff hi.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top]
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp'.le] using
      integrable_power_of_exponential hp one_pos hi'.1
  have ht := power_tendsto_zero_of_exponential (ρ := fun _ => ρ) (P := P) hp he
  have hr := ht.rpow_const (Or.inr (inv_pos.mpr hp').le)
  rw [Real.zero_rpow (inv_pos.mpr hp').ne'] at hr
  exact hr.congr' (hm.mono fun _ hi => (real_lpNorm hp' hi.aestronglyMeasurable).symm)

/-- Along any filter for which the number of controlled magnetic pairs
diverges, the centered average goes to zero in every finite Lᵖ norm. -/
theorem controlled_norm_zero [IsProbabilityMeasure ρ] {n : ι → ℕ}
    (hn : Tendsto n l atTop) {X Y : (i : ι) → Fin (n i) → Ω → ℝ}
    {B : ℝ} (hB : 0 < B) (h : ∀ᶠ i in l, Controlled ρ (X i) (Y i) B)
    {p : ℝ} (hp : 1 ≤ p) :
    (∀ᶠ i in l, MemLp (average ρ (X i) (Y i)) (ENNReal.ofReal p) ρ) ∧
    Tendsto (fun i => lpNorm (average ρ (X i) (Y i)) (ENNReal.ofReal p) ρ) l (𝓝 0) := by
  apply lpNorm_zero_of_exponential _ hp
  · intro t ht
    filter_upwards [h, hn.eventually (average_exponential B t hB ht)] with i hi he
    obtain ⟨h₁, h₂, _⟩ := he _ _ _ hi
    exact ⟨h₁, h₂⟩
  filter_upwards [h] with i hi
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ =>
    ((hi.measurable_left j).mul (hi.measurable_right j)).sub measurable_const)

end StressTensor.IsingIII.Score
end
