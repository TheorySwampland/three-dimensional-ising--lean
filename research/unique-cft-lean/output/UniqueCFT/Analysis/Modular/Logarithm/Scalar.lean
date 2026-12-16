module

public import UniqueCFT.Analysis.Modular.Scalar
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar resolvent gaps have a uniform integrable one-sided error.
For small t their negative part is uniformly bounded. For large t the
positive part is bounded by the difference of two scalar resolvents. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter MeasureTheory Set
open scoped Topology

/-- The scalar integrand in the bounded transform coordinate. -/
def scalarGap (t s : ℝ) : ℝ := s / (1 - s + t * s) - 1 / (1 + t)

/-- Use the positive sign near zero and the negative sign near infinity. -/
def sign (t : ℝ) : ℝ := if t ≤ 1 then 1 else -1

variable {s t : ℝ}

theorem denominator_pos (ht : 0 < t) (hs : s ∈ Axis) : 0 < 1 - s + t * s := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, sub_zero, mul_zero, add_zero]
    exact one_pos
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos ht h)

theorem continuousOn_scalarGap (ht : 0 < t) : ContinuousOn (scalarGap t) Axis :=
  (continuousOn_id.div (by fun_prop) (fun _ hs => (denominator_pos ht hs).ne')).sub
    continuousOn_const

theorem norm_sign (t : ℝ) : ‖sign t‖ = 1 := by unfold sign; split <;> simp

theorem scalarGap_bound (ht : 0 < t) (hs : s ∈ Axis) :
    |scalarGap t s| ≤ sign t * scalarGap t s + 4 / (1 + t) ^ 2 := by
  have hd := denominator_pos ht hs
  have hp : 0 < 1 + t := by positivity
  have he : 0 ≤ 4 / (1 + t) ^ 2 := by positivity
  unfold sign
  split
  · have h₀ : -(1 / (1 + t)) ≤ scalarGap t s :=
      by
        unfold scalarGap
        linarith [div_nonneg hs.1 hd.le]
    have h₁ : 2 * (1 / (1 + t)) ≤ 4 / (1 + t) ^ 2 := by field_simp; linarith
    rw [one_mul, abs_le]
    constructor <;> linarith
  · have h₀ : scalarGap t s ≤ 1 / t - 1 / (1 + t) := by
      refine sub_le_sub ?_ le_rfl
      exact (div_le_div_iff₀ hd ht).mpr (by linarith [hs.2])
    have h₁ : 2 * (1 / t - 1 / (1 + t)) ≤ 4 / (1 + t) ^ 2 := by field_simp; linarith
    rw [neg_one_mul, abs_le]
    constructor <;> linarith

theorem integrable_error :
    IntegrableOn (fun t : ℝ => 4 / (1 + t) ^ 2) (Ioi 0) := by
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun u : ℝ => -(4 / (1 + u))) (4 / (1 + t) ^ 2) t := by
    have hp : 0 ≤ t := ht
    simpa [neg_div] using! ((hasDerivAt_const t (4 : ℝ)).div ((hasDerivAt_id' t).const_add 1) (by positivity)).neg
  have hl : Tendsto (fun u : ℝ => -(4 / (1 + u))) atTop (𝓝 0) := by
    simpa only [neg_zero] using! ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
      (tendsto_atTop_add_const_left _ 1 tendsto_id)).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => by positivity) hl

/-- Integrability is supplied by Fubini, so the primitive can be
evaluated without a second absolute-integrability argument. -/
theorem scalarGap_integral (hs : 0 < s) (hs' : s < 1)
    (hi : IntegrableOn (fun t => scalarGap t s) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), scalarGap t s) = -logRatio s := by
  have h₁ := sub_pos.mpr hs'
  let f (t : ℝ) := Real.log (1 - s + t * s) - Real.log (1 + t)
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt f (scalarGap t s) t := by
    have hp : 0 ≤ t := ht
    simpa only [one_mul] using! ((((hasDerivAt_id' t).mul_const s).const_add (1 - s)).log
      (by positivity)).sub (((hasDerivAt_id' t).const_add 1).log (by positivity))
  have ht : Tendsto f atTop (𝓝 (Real.log s)) := by
    have hz : Tendsto (fun t : ℝ => (1 - 2 * s) / (1 + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have hr := hz.const_add s
    rw [add_zero] at hr
    refine (hr.log hs.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold f
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht, logRatio,
    Real.log_div h₁.ne' hs.ne']
  simp [f]

end UniqueCFT.Modular.Logarithm
end
