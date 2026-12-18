module

public import StressTensor.Affine.Locality.Layout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The loss between physical distance and the chosen band width
is uniform in the scale, the truncation widths and the sites. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def factor (C N : ℝ) := 4 * C * (50000:ℝ) ^ N

theorem factor_pos {C : ℝ} (hC : 0 < C) (N : ℝ) : 0 < factor C N := by
  unfold factor
  positivity

theorem pay {C N x t : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (ht : 0 < t)
    (h : t ≤ 50000 * x) : 4 * C * x ^ (-N) ≤ factor C N * t ^ (-N) := by
  have h₀ : 0 < x := by linarith
  have hh := Real.rpow_le_rpow_of_nonpos ht h (neg_nonpos.mpr hN)
  have hf : 0 ≤ factor C N := by unfold factor; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hf)
  rw [factor, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 50000) h₀.le,
      ← mul_assoc, mul_assoc (4*C), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 50000),
      mul_inv_cancel₀ (by positivity), mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {D : Finset Site} {a b c f : Setting D}
    {s : ℕ} {α d l H N C L W X : ℝ} {o y z : Site} {u : Velocity}
    {R : Action ν D μ s α d l H N C}

theorem Layout.cost (h : Layout R a b c f y L W X) (hs : 0 < s) (hl : l ≤ 1)
    (hC : 0 < C) (hN : 0 ≤ N) (hz : (latticeRadius (z-y):ℝ) ≤ X)
    (ho : (latticeRadius (o-y):ℝ) ≤ 49*L) (hu : Small o s l H u) :
    L2Bound μ (R.rectangle a b c f u) (factor C N * weight s z o X ^ (-N)) := by
  let k := step o y X
  have hp := weight_pos s z o h.pos
  rcases lt_or_ge k (2*s) with hk | hk
  · refine (R.crude h.ha.allowed h.hb h.hc.allowed h.hf hu).mono ?_
    simpa only [Real.one_rpow, mul_one] using pay hC.le hN hp
      (show weight s z o X ≤ 50000 * 1 by rw [mul_one]; exact short_weight hz hs rfl hk)
  have hsize := step_upper h.pos (h.distance.trans
    (mul_le_mul_of_nonneg_left h.nested (by norm_num))) ho
  have hp' := pay hC.le hN hp (long_weight hz hs rfl hk)
  have hk' : 0 < k := by omega
  rcases le_or_gt (latticeRadius (o-y)) (16*k) with ht | ht
  · refine (h.near rfl hk hsize ht hu).mono (le_trans ?_ hp')
    rw [← mul_assoc]
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
      (neg_nonpos.mpr hN)) (by positivity) (by positivity)
  refine (h.far rfl hk hsize ht hl hC.le hu).mono (le_trans ?_ hp')
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end StressTensor.Affine.Locality
end
