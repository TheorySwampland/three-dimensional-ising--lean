module

public import StressTensor.Affine.Locality.Young
import Mathlib.Tactic.Positivity

/-! The eighth moment of the band error pays for a second moment of
the score difference under the *joint* true report. No lower bound on
the probability of a particular exterior pattern is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory UniqueCFT.Observation
open Translation (IntegralBound)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ρ : Measure Y} {q r e f v w : X → ℝ} {K a B : ℝ}

theorem pull_moment {g : Y → ℝ} {U : X → Y} {p : ℝ} (h : MeasurePreserving U μ ρ)
    (hg : Measurable g) (hb : RpowBound ρ g p K) :
    RpowBound μ (g ∘ U) p K := by
  refine ⟨h.integrable_comp_of_integrable hb.integrable, ?_⟩
  have he := hb.integral_le
  rw [← h.map_eq, integral_map h.aemeasurable (hg.pow_const p).aestronglyMeasurable] at he
  exact he

private theorem eighth (h : RpowBound μ q 8 K) : IntegralBound μ (fun x => q x ^ 8) K := by
  have he (x : X) : q x ^ (8 : ℝ) = q x ^ (8 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (q x) 8
  exact ⟨by simpa only [he] using h.integrable, by simpa only [he] using h.integral_le⟩

private theorem inverse (h : RpowBound μ r (-16) K) (hr : ∀ x, 0 < r x) :
    IntegralBound μ (fun x => (r x)⁻¹ ^ 16) K := by
  have he (x : X) : r x ^ (-(16 : ℝ)) = (r x)⁻¹ ^ (16 : ℕ) := by
    rw [Real.rpow_neg (hr x).le, inv_pow]
    exact congrArg Inv.inv (by exact_mod_cast Real.rpow_natCast (r x) 16)
  exact ⟨by simpa only [he] using h.integrable, by simpa only [he] using h.integral_le⟩

private theorem normalized (h : RpowBound μ e 8 (a ^ 8)) (ha : 0 < a) :
    IntegralBound μ (fun x => (e x / a) ^ 8) 1 := by
  have he := eighth h
  simp only [div_pow]
  refine ⟨he.integrable.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (by positivity), one_mul]
  exact he.le

theorem change_l2 (hq : IsDensity μ q) (mq : Measurable q) (hq' : ∀ x, 0 < q x)
    (hr : ∀ x, 0 < r x) (hf : Measurable f) (ha : 0 < a)
    (hQ : RpowBound μ q 8 K) (hD : RpowBound μ r (-16) K)
    (hE : RpowBound μ e 8 (a ^ 8))
    (hV : IntegralBound μ (fun x => v x ^ 4) B)
    (hW : IntegralBound μ (fun x => w x ^ 4) B)
    (hle : ∀ x, |f x| ≤ 3 * (r x)⁻¹ * e x * max |v x| |w x|) :
    L2Bound (densityMeasure μ q) f (3 * a * Real.sqrt (K + K + 1 + (B + B))) := by
  have H := ((((eighth hQ).add (inverse hD hr)).add (normalized hE ha)).add (hV.add hW)).scale
    (sq_nonneg (3 * a))
  have hi : IntegralBound (densityMeasure μ q) (fun x => f x ^ 2)
      ((3 * a) ^ 2 * (K + K + 1 + (B + B))) :=
    IntegralBound.under_density hq (H.mono (mq.mul (hf.pow_const _))
      (fun x => mul_nonneg (hq' _).le (sq_nonneg _))
      (fun x => weighted_change_le (hq' x).le ha (hle x)))
  have hK : 0 ≤ K := hQ.nonneg (.of_forall fun x => (hq' x).le)
  have hB : 0 ≤ B := (integral_nonneg fun x => by positivity).trans hV.le
  refine L2Bound.of_integral_le ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    hi.integrable) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hi.le

end StressTensor.Affine.Locality
end
