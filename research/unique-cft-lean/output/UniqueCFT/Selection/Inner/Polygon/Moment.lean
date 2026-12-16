module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized short-arm moment. Multiplication by the decreasing
density is justified only after a fixed-time upper bound is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


/-- First-slope moment at exponent γ. -/
def slopeMoment (γ : ℝ) (j : ℝ → ℝ) :=
  ∫ v in Ioc 0 1, γ * v ^ (γ-1) * j v

variable {γ v a C : ℝ} {j : ℝ → ℝ}

theorem integrable_power (ha : -1 < a) (hv : 0 ≤ v) :
    IntegrableOn (fun u => u ^ a) (Ioc 0 v) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mp
    (intervalIntegral.intervalIntegrable_rpow' ha)

theorem integral_power (ha : -1 < a) (hv : 0 ≤ v) :
    (∫ u in Ioc 0 v, u ^ a) = v ^ (a+1) / (a+1) := by
  rw [← intervalIntegral.integral_of_le hv, integral_rpow (.inl ha),
    zero_rpow (show a + 1 ≠ 0 by linarith), sub_zero]

theorem integral_power_density (hγ : 0 < γ) (hv : 0 ≤ v) :
    (∫ u in Ioc 0 v, γ * u ^ (γ-1)) = v ^ γ := by
  rw [integral_const_mul, integral_power (by linarith only [hγ]) hv, sub_add_cancel,
    mul_div_cancel₀ _ hγ.ne']

theorem integrable_moment (hγ : 0 < γ) (hm : Measurable j)
    (hb : ∀ u ∈ Ioc (0 : ℝ) 1, j u ∈ Icc 0 C) :
    IntegrableOn (fun u => γ * u ^ (γ-1) * j u) (Ioc 0 1) := by
  have hi := ((integrable_power (show -1 < γ-1 by linarith only [hγ])
    zero_le_one).const_mul γ).mul_const C
  refine hi.mono' (((measurable_id.pow_const (γ-1)).const_mul γ).mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hn := mul_nonneg hγ.le (rpow_nonneg hu.1.le (γ-1))
  rw [Real.norm_of_nonneg (mul_nonneg hn (hb u hu).1)]
  exact mul_le_mul_of_nonneg_left (hb u hu).2 hn

theorem slopeMoment_nonneg (hγ : 0 < γ) (hj : ∀ u, 0 < u → 0 ≤ j u) :
    0 ≤ slopeMoment γ j := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_nonneg (mul_nonneg hγ.le (rpow_nonneg hu.1.le _)) (hj _ hu.1)

/-- The moment controls each extension derivative by monotonicity. -/
theorem slopeMoment_pointwise (hγ : 0 < γ) (hj : ∀ u, 0 < u → 0 ≤ j u)
    (hm : AntitoneOn j (Ici 0)) (hi : IntegrableOn (fun u => γ * u ^ (γ-1) * j u) (Ioc 0 1))
    (hv : v ∈ Ioc (0 : ℝ) 1) : j v ≤ slopeMoment γ j * v ^ (-γ) := by
  rw [rpow_neg hv.1.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hv.1 _), mul_comm,
    ← integral_power_density hγ hv.1.le, ← integral_mul_const]
  have hs : Ioc 0 v ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hv.2
  have hk := ((integrable_power (show -1 < γ-1 by linarith only [hγ])
    hv.1.le).const_mul γ).mul_const (j v)
  refine (integral_mono_ae hk (hi.mono_set hs) ?_).trans
    (setIntegral_mono_set hi ?_ (.of_forall fun _ hx => hs hx))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_le_mul_of_nonneg_left (hm hu.1.le hv.1.le hu.2)
      (mul_nonneg hγ.le (rpow_nonneg hu.1.le _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (mul_nonneg hγ.le (rpow_nonneg hu.1.le _)) (hj _ hu.1)

/-- A direct power bound for the integral up to v. -/
theorem integral_le_power (hγ : γ < 1) (hv : 0 ≤ v) (hi : IntegrableOn j (Ioc 0 v))
    (hp : ∀ u ∈ Ioc (0 : ℝ) v, j u ≤ C * u ^ (-γ)) :
    (∫ u in Ioc 0 v, j u) ≤ C / (1-γ) * v ^ (1-γ) := by
  have he : -1 < -γ := neg_lt_neg hγ
  refine (integral_mono_ae hi ((integrable_power he hv).const_mul C)
    ((ae_restrict_mem measurableSet_Ioc).mono hp)).trans_eq ?_
  rw [integral_const_mul, integral_power he hv, show -γ+1 = 1-γ by ring]
  ring

end UniqueCFT.Selection.FiniteArm
end
