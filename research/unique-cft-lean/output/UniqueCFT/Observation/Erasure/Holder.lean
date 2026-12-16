module

public import UniqueCFT.Observation.Erasure.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A nonnegative test under two weights. The test need not be bounded.
The power loss is explicit, including when its expectation vanishes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open MeasureTheory Real Filter UniqueCFT.Observation

variable {p K : ℝ}

/-- Exponent left after one Hölder comparison at order `p`. -/
def rate (p : ℝ) : ℝ := 1 - 1 / p

theorem rate_pos (hp : 1 < p) : 0 < rate p :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)

theorem rate_lt_one (hp : 1 < p) : rate p < 1 :=
  sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans hp))

theorem rate_add (p : ℝ) : rate p + 1 / p = 1 := sub_add_cancel _ _

private theorem holder_identity {u v h : ℝ} (hp : 1 < p)
    (hu : 0 < u) (hv : 0 < v) (hh : 0 ≤ h) :
    u * h = (v * h) ^ rate p * (h * (u ^ p * v ^ (1 - p))) ^ (1 / p) := by
  have hp' := zero_lt_one.trans hp
  have hr := rate_pos hp
  have hs := one_div_pos.mpr hp'
  have hv' : rate p + (1 - p) * (1 / p) = 0 := by
    unfold rate
    field_simp
    ring
  rw [Real.mul_rpow hv.le hh, Real.mul_rpow hh (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hv.le _),
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le]
  calc
    _ = u ^ (p * (1 / p)) * h ^ (rate p + 1 / p) * v ^ (rate p + (1 - p) * (1 / p)) := by
      rw [rate_add, hv', Real.rpow_zero, Real.rpow_one, mul_one_div_cancel hp'.ne',
        Real.rpow_one, mul_one]
    _ = _ := by
      rw [Real.rpow_add_of_nonneg hh hr.le hs.le, Real.rpow_add hv]
      ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v h : X → ℝ}

/-- Hölder change of weight for an arbitrary nonnegative test, with the
residual weighted moment given explicitly. -/
theorem integral_test_le (hp : 1 < p) (hK : 1 ≤ K)
    (hu : ∀ᵐ x ∂μ, 0 < u x) (hv : ∀ᵐ x ∂μ, 0 < v x)
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hi : Integrable (fun x => v x * h x) μ)
    (hm : Bound μ (fun x => h x * (u x ^ p * v x ^ (1 - p))) K) :
    (∫ x, u x * h x ∂μ) ≤ K * (∫ x, v x * h x ∂μ) ^ rate p := by
  have hs := one_div_pos.mpr (zero_lt_one.trans hp)
  have hvh : ∀ᵐ x ∂μ, 0 ≤ v x * h x := by
    filter_upwards [hv, hh] with x hx hy using mul_nonneg hx.le hy
  have he := (integral_geometric_mean (rate_pos hp) hs (rate_add p)
    hi hm.integrable hvh hm.nonneg).2
  have hk : K ^ (1 / p) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hK ((div_le_one (zero_lt_one.trans hp)).mpr hp.le)).trans_eq
      (Real.rpow_one _)
  rw [mul_comm K]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (he.trans
    (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (integral_nonneg_of_ae hm.nonneg) hm.integral_le hs.le).trans hk)
      (Real.rpow_nonneg (integral_nonneg_of_ae hvh) _)))
  filter_upwards [hu, hv, hh] with x hx hy hz using holder_identity hp hx hy hz

/-- A bounded event test can be discarded in the residual moment. -/
theorem integral_event_le (hp : 1 < p) (hK : 1 ≤ K)
    (hu : ∀ᵐ x ∂μ, 0 < u x) (hv : ∀ᵐ x ∂μ, 0 < v x)
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x) (hh' : ∀ᵐ x ∂μ, h x ≤ 1) (hm : AEMeasurable h μ)
    (hi : Integrable (fun x => v x * h x) μ)
    (hb : Bound μ (fun x => u x ^ p * v x ^ (1 - p)) K) :
    (∫ x, u x * h x ∂μ) ≤ K * (∫ x, v x * h x ∂μ) ^ rate p := by
  refine integral_test_le hp hK hu hv hh hi
    (hb.of_le (hm.mul hb.integrable.aemeasurable) ?_ ?_)
  · filter_upwards [hh, hb.nonneg] with x hx hy using mul_nonneg hx hy
  · filter_upwards [hh', hb.nonneg] with x hx hy using mul_le_of_le_one_left hy hx

/-- Compose two power comparisons without enlarging either constant. -/
theorem power_comp {a b c C D r s : ℝ}
    (ha : a ≤ C * b ^ r) (hb : b ≤ D * c ^ s)
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hb₀ : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    a ≤ C * D * c ^ (s * r) := by
  refine ha.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb₀ hb hr) hC).trans ?_)
  rw [Real.mul_rpow (zero_le_one.trans hD) (Real.rpow_nonneg hc _), Real.rpow_mul hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hD hr').trans_eq (Real.rpow_one _))
    (Real.rpow_nonneg (Real.rpow_nonneg hc _) _)) hC

end UniqueCFT.Erasure
end
