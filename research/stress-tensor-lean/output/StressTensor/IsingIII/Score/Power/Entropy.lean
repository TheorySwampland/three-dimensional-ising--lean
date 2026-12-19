module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A fixed power strictly above one controls the logarithmic moment.
The comparison constant is independent of both the law and the mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory
open scoped Topology

private theorem one_add_rpow_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) :
    (1 + x) ^ q ≤ 2 ^ q * (1 + x ^ q) := by
  have hp := Real.rpow_nonneg hx q
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : 1 + x ≤ 2) hq).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  calc
    _ ≤ (2 * x) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
    _ = 2 ^ q * x ^ q := Real.mul_rpow (by norm_num) hx
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem logarithmic_bound {x q : ℝ} (hx : 0 ≤ x) (hq : 1 < q) :
    x * Real.log (1 + x) ≤ 2 ^ q / (q - 1) * (1 + x ^ q) := by
  have hd : 0 < q - 1 := sub_pos.mpr hq
  have hp : 0 < 1 + x := by positivity
  calc
    _ ≤ (1 + x) * Real.log (1 + x) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))
    _ ≤ (1 + x) * ((1 + x) ^ (q - 1) / (q - 1)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp.le hd) hp.le
    _ = (1 + x) ^ q / (q - 1) := by
      rw [← mul_div_assoc, mul_comm, ← Real.rpow_add_one hp.ne', sub_add_cancel]
    _ ≤ (2 ^ q * (1 + x ^ q)) / (q - 1) :=
      div_le_div_of_nonneg_right (one_add_rpow_le hx (by linarith)) hd.le
    _ = _ := by ring

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {q : ℝ}

private theorem power_integrable (hq : 1 < q) {Y : Ω → ℝ}
    (hY : MemLp Y (ENNReal.ofReal q) ρ) :
    Integrable (fun ω => |Y ω| ^ q) ρ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ q by linarith)]
    using hY.integrable_norm_rpow'

/-- On a probability space, a finite moment of order strictly above one
gives both the first moment and the logarithmic moment. -/
theorem entropy_of_power (hq : 1 < q) {Y : Ω → ℝ} (hY : MemLp Y (ENNReal.ofReal q) ρ) :
    Integrable Y ρ ∧ Integrable (fun ω => |Y ω| * Real.log (1 + |Y ω|)) ρ := by
  have hp : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hm : AEMeasurable (fun ω => |Y ω|) ρ := hY.aemeasurable.norm
  have hl : AEMeasurable (fun ω => Real.log (1 + |Y ω|)) ρ :=
    (aemeasurable_const.add hm).log
  have hb := ((integrable_const (μ := ρ) (1 : ℝ)).add (power_integrable hq hY)).const_mul
    (2 ^ q / (q - 1))
  refine ⟨hY.integrable hp, hb.mono' (hm.mul hl).aestronglyMeasurable (.of_forall fun ω => ?_)⟩
  have hlog : 0 ≤ Real.log (1 + |Y ω|) := Real.log_nonneg (by linarith [abs_nonneg (Y ω)])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hlog)]
  exact logarithmic_bound (abs_nonneg _) hq

/-- The same comparison passes divergence along the positive mesh filter
to each fixed real power greater than one. -/
theorem power_diverges_of_entropy (hq : 1 < q) (Y : ℝ → Ω → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), MemLp (Y a) (ENNReal.ofReal q) ρ)
    (h : Tendsto (fun a => ∫ ω, |Y a ω| * Real.log (1 + |Y a ω|) ∂ρ)
      (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun a => ∫ ω, |Y a ω| ^ q ∂ρ) (𝓝[>] (0 : ℝ)) atTop := by
  let C := 2 ^ q / (q - 1)
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr hq)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hY, tendsto_atTop.mp h (C * (1 + b))] with a ha hb
  have hp := power_integrable hq ha
  have hc := integrable_const (μ := ρ) (1 : ℝ)
  have he := integral_mono (entropy_of_power hq ha).2 ((hc.add hp).const_mul C)
    (fun ω => logarithmic_bound (abs_nonneg (Y a ω)) hq)
  simp only [Pi.add_apply, integral_const_mul, integral_add hc hp, integral_const,
    probReal_univ, one_smul] at he
  exact (add_le_add_iff_left 1).mp ((mul_le_mul_iff_right₀ hC).mp (hb.trans he))

end StressTensor.IsingIII.Score
end
