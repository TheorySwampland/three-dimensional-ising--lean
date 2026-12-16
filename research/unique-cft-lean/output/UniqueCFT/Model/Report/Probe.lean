module

public import UniqueCFT.Model.Report.Separate
public import UniqueCFT.Lattice.Report.Restart.Even
import IsingI.Compose
import IsingI.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A calibrated even bit sees a definite change in the magnetic
gain. The two readings at relative amplitudes one and one half can
be preserved while shrinking the physical support arbitrarily. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Probe

open MeasureTheory Filter Restart QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {v α β ρ : ℝ}

theorem gauge_difference (v α β : ℝ) :
    Restart.gauge (β*v) - Restart.gauge (α*v) =
      (β-α)*((β+α)*v^2 / (4*(1+(β*v)^2)*(1+(α*v)^2))) := by
  rw [Restart.gauge,Restart.gauge]
  field_simp
  ring

theorem gauge_gap (hv : v ≠ 0) : Restart.gauge ((1/2)*v) < Restart.gauge v := by
  rw [← sub_pos]
  have h := gauge_difference v (1/2) 1
  rw [one_mul] at h
  rw [h]
  positivity

theorem gauge_lower (v : ℝ) (ha : α ∈ Set.Icc (1/2:ℝ) 2) (hb : β ∈ Set.Icc (1/2:ℝ) 2)
    (h : α ≤ β) :
    (β-α)*((Restart.gauge v - Restart.gauge ((1/2)*v))/64) ≤ Restart.gauge (β*v) - Restart.gauge (α*v) := by
  have he := gauge_difference v (1/2) 1
  rw [one_mul] at he
  rw [gauge_difference,he]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  have hα : α^2 ≤ 4 := by nlinarith only [ha.1,ha.2]
  have hβ : β^2 ≤ 4 := by nlinarith only [hb.1,hb.2]
  have h₁ : 4*(1+(β*v)^2) ≤ 4*(4*(1+v^2)) := by
    linarith only [mul_le_mul_of_nonneg_right hβ (sq_nonneg v)]
  have h₂ : 1+(α*v)^2 ≤ 16*(1+((1/2)*v)^2) := by
    linarith only [mul_le_mul_of_nonneg_right hα (sq_nonneg v)]
  have h₃ : 4*(1+(β*v)^2)*(1+(α*v)^2) ≤
      4*(1+v^2)*(1+((1/2)*v)^2)*64 :=
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
  rw [← mul_div_assoc,div_div]
  have ha' : 0 < α := lt_of_lt_of_le (by norm_num) ha.1
  have hb' : 0 < β := lt_of_lt_of_le (by norm_num) hb.1
  exact div_le_div₀ (by positivity) (by
    linarith only [mul_le_mul_of_nonneg_right
      (show (1-1/2)*(1+1/2) ≤ β+α by linarith only [ha.1,hb.1]) (sq_nonneg v)])
    (by positivity) h₃

def reading (μ : FieldLaw) (f : RealTest) := ((evenSensor f).law μ).mass true

theorem reading_eq (μ : FieldLaw) (f : RealTest) :
    reading μ f = ∫ ω, Restart.gauge (ω f) ∂μ.toMeasure := rfl

theorem continuous_reading (f : RealTest) : Continuous (fun μ => reading μ f) :=
  (evenSensor f).continuous_mass true

theorem gap (hn : IsVarianceNormalized p μ) :
    0 < reading μ p.test - reading μ ((1/2:ℝ) • p.test) := by
  have hi (f : RealTest) : Integrable (fun ω : TemperedField => Restart.gauge (ω f)) μ.toMeasure :=
    (evenSensor f).integrable μ true
  have hp (ω : TemperedField) :
      0 ≤ Restart.gauge (ω p.test) - Restart.gauge (ω ((1/2:ℝ) • p.test)) := by
    rw [map_smul,smul_eq_mul]
    by_cases h : ω p.test = 0
    · simp [h]
    exact sub_nonneg.mpr (gauge_gap h).le
  rw [reading_eq,reading_eq,← integral_sub (hi _) (hi _)]
  apply lt_of_le_of_ne (integral_nonneg hp)
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg hp ((hi _).sub (hi _))).mp h.symm
  have hm : (fun ω : TemperedField => (ω p.test)^2) =ᵐ[μ.toMeasure] fun _ => 0 := by
    filter_upwards [hz] with ω hω
    change Restart.gauge (ω p.test) - Restart.gauge (ω ((1/2:ℝ) • p.test)) = 0 at hω
    rw [map_smul,smul_eq_mul] at hω
    by_cases he : ω p.test = 0
    · simp [he]
    exact ((gauge_gap he).ne' (sub_eq_zero.mp hω)).elim
  have hu := integral_congr_ae hm
  rw [hn.2.2,integral_zero] at hu
  exact one_ne_zero hu

end UniqueCFT.Report.Probe
end
