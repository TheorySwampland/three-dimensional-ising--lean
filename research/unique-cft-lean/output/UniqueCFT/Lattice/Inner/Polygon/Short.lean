module

public import UniqueCFT.Lattice.Inner.Polygon.Physical
public import UniqueCFT.Geometry.Polygon.Parameter
public import UniqueCFT.Selection.Inner.Polygon.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Short-arm control near the common disk endpoint. The loss is
integrable in the distance to the endpoint in log coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

variable (ν : CriticalState) {γ q s w : ℝ} {n : ℕ}

theorem rawPolygonMoment_nonneg (hγ : 0 < γ) (s : ℝ) :
    0 ≤ rawPolygonMoment ν γ s :=
  slopeMoment_nonneg hγ (fun _ hv => (residual_bounds ν unitTest hv.le s).1)

theorem measurable_rawPolygonMoment (γ : ℝ) : Measurable (rawPolygonMoment ν γ) := by
  have hm : Measurable (fun p : ℝ × ℝ => γ * p.2 ^ (γ-1) * residual ν (fun _ => 1) p.2 p.1) :=
    ((measurable_snd.pow_const _).const_mul _).mul
      (measurable_profileRemainder (planeStripEntropy ν)
        (continuous_exp.measurable.comp measurable_fst) measurable_snd measurable_const)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

namespace PolygonLabel

theorem relative_side_ge (hn : 2 ≤ n) (hq : 0 < q) (hs : s < log q) :
    (log q - s) / n ≤ side n q (exp s) / exp s := by
  have he := add_one_le_exp (log q - s)
  rw [exp_sub, exp_log hq] at he
  have hw : log q - s ≤ (q - exp s) / exp s := by
    rw [sub_div, div_self (exp_pos _).ne']
    exact le_sub_iff_add_le.mpr he
  have ht : 1 / (n : ℝ) ≤ 2 * tan (turn n / 2) :=
    (div_le_div_of_nonneg_right (by linarith only [pi_gt_three] : (1:ℝ) ≤ π)
      (Nat.cast_nonneg n)).trans (by change turn n ≤ _; linarith only [(tan_bounds hn).1])
  rw [side, mul_div_assoc, div_eq_mul_one_div (log q - s), mul_comm (log q - s)]
  exact mul_le_mul ht hw (sub_nonneg.mpr hs.le) ((by positivity : (0:ℝ) ≤ 1 / (n:ℝ)).trans ht)

theorem short_power (hγ : 0 < γ) (hw : 0 < w) (hn : 1 ≤ (n:ℝ)) :
    (min (w/n) 1) ^ (-γ) ≤ endpointKernel γ w * (n:ℝ)^γ := by
  have hp := zero_lt_one.trans_le hn
  rcases le_total (w/n) 1 with h | h
  · rw [min_eq_left h, div_rpow hw.le hp.le, rpow_neg hp.le, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (rpow_nonneg hp.le _)
  · rw [min_eq_right h, one_rpow]
    exact one_le_mul_of_one_le_of_one_le (endpointKernel_ge γ hw.le) (one_le_rpow hn hγ.le)

theorem residual_short (hγ : 0 < γ) (hn : 2 ≤ n) (hq : 0 < q) (hs : s < log q) :
    residual ν (fun _ => 1) (side n q (exp s) / exp s) s ≤
      endpointKernel γ (log q - s) * (n:ℝ)^γ * rawPolygonMoment ν γ s := by
  let f := fun v => residual ν (fun _ => 1) v s
  have hm : AntitoneOn f (Ici 0) :=
    profileRemainder_antitone (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
      (exp_pos s) unitTest.mask
  have hi : IntegrableOn (fun v => γ * v ^ (γ-1) * f v) (Ioc 0 1) :=
    integrable_moment hγ (measurable_profileRemainder (planeStripEntropy ν)
      measurable_const measurable_id measurable_const) (fun _ hv => residual_bounds ν unitTest hv.1.le s)
  have hw := sub_pos.mpr hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hp := lt_min (div_pos hw (zero_lt_one.trans_le hn')) zero_lt_one
  have hv := (min_le_left _ (1:ℝ)).trans (relative_side_ge hn hq hs)
  refine (hm hp.le (hp.le.trans hv) hv).trans ?_
  have hb := slopeMoment_pointwise hγ (fun _ hu => (residual_bounds ν unitTest hu.le s).1)
    hm hi ⟨hp,min_le_right _ _⟩
  exact hb.trans ((mul_le_mul_of_nonneg_left (short_power hγ hw hn')
    (rawPolygonMoment_nonneg ν hγ s)).trans_eq (mul_comm _ _))

end PolygonLabel
end UniqueCFT.Selection.FiniteArm
end
