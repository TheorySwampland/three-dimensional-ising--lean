module

public import UniqueCFT.Selection.PotentialAngle
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! Control the full angular average using a one-sided estimate on
the upper part of the angular interval. The same dilation of the
power-law density as in the endpoint comparison moves the omitted
positive excess into the observed range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Interval

variable {ρ H J : ℝ → ℝ} {p K : ℝ}

private theorem subinterval {f : ℝ → ℝ} {a b : ℝ}
    (h : IntervalIntegrable f volume 0 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  apply h.mono_set
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

private theorem integrated_max {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun u => max (f u) 0) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  exact (show Integrable f (volume.restrict (Ioc 0 1)) from h).sup (integrable_const 0)

/-- The omitted lower third of a positive excess costs at most the
strict fraction (2/3)^p of its entire integral. -/
private theorem AngleDensity.lower_third (h : AngleDensity ρ p)
    (hm : MonotoneOn H (Ioc 0 1))
    (hi : IntervalIntegrable (fun u => ρ u * H u) volume 0 1) (K : ℝ) :
    let f (u : ℝ) := max (ρ u * H u - ρ u * K) 0
    (∫ u in (0 : ℝ)..(1 / 3), f u) ≤ (2 / 3 : ℝ) ^ p * ∫ u in (0 : ℝ)..1, f u := by
  intro f
  have hf : IntervalIntegrable f volume 0 1 := integrated_max (hi.sub (h.integrable.mul_const K))
  have hp : 0 ≤ (2 / 3 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
  have hhalf := subinterval hf le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hthird := subinterval hf le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have hscaled : IntervalIntegrable (fun u => f (2 / 3 * u)) volume 0 (1 / 2) := by
    convert hthird.comp_mul_left (c := (2 / 3 : ℝ)) using 1 <;> norm_num
  have he := intervalIntegral.integral_mono_on_of_le_Ioo
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (hscaled.const_mul (2 / 3))
    (hhalf.const_mul ((2 / 3 : ℝ) ^ p)) (by
      intro u hu
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith only [hu.2]⟩
      have hv : 2 / 3 * u ≤ u := by linarith only [hu.1]
      have hh := hm (show 2 / 3 * u ∈ Ioc (0 : ℝ) 1 from
        ⟨mul_pos (by norm_num) hu.1, hv.trans hu'.2.le⟩) (Ioo_subset_Ioc_self hu') hv
      unfold f
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_zero,
        mul_max_of_nonneg _ _ hp, mul_zero, mul_sub, mul_sub,
        ← mul_assoc (2 / 3 : ℝ), ← mul_assoc (2 / 3 : ℝ), h.rescale hu,
        ← mul_assoc ((2 / 3 : ℝ) ^ p), ← mul_assoc ((2 / 3 : ℝ) ^ p)]
      exact max_le_max (sub_le_sub (mul_le_mul_of_nonneg_left hh (mul_nonneg hp (h.nonneg u hu'))) le_rfl) le_rfl)
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero,
    show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num, intervalIntegral.integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    le_rfl (by norm_num) (by norm_num) (Eventually.of_forall fun _ => le_max_right _ _) hf) hp)

/-- A pointwise upper estimate on the observed angle range suffices to
bound the entire angular average. J is the already weighted nonnegative
error and may be estimated with a different angular density. -/
theorem AngleDensity.tail_upper (h : AngleDensity ρ p)
    (hm : MonotoneOn H (Ioc 0 1))
    (hi : IntervalIntegrable (fun u => ρ u * H u) volume 0 1)
    (hj : IntervalIntegrable J volume 0 1)
    (hn : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ J u)
    (hu : ∀ᵐ u ∂volume.restrict (Icc (1 / 3 : ℝ) 1), ρ u * (H u - K) ≤ J u) :
    (∫ u in (0 : ℝ)..1, ρ u * H u) ≤ K + angleCost p * ∫ u in (0 : ℝ)..1, J u := by
  let f (u : ℝ) := max (ρ u * H u - ρ u * K) 0
  have hf : IntervalIntegrable f volume 0 1 := integrated_max (hi.sub (h.integrable.mul_const K))
  have hthird : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hthird' : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have htail := intervalIntegral.integral_mono_ae_restrict hthird'
    (subinterval hf hthird hthird' le_rfl) (subinterval hj hthird hthird' le_rfl) (by
      filter_upwards [hu, ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc hthird le_rfl) hn] with u hu' hn'
      exact max_le (by rw [← mul_sub]; exact hu') hn')
  have hj' : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] J :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hn
  have hupper := htail.trans
    (intervalIntegral.integral_mono_interval hthird hthird' le_rfl hj' hj)
  have hsub := intervalIntegral.integral_mono_on zero_le_one
    (hi.sub (h.integrable.mul_const K)) hf (fun _ _ => le_max_left _ _)
  rw [intervalIntegral.integral_sub hi (h.integrable.mul_const _),
    intervalIntegral.integral_mul_const, h.mass, one_mul] at hsub
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (subinterval hf le_rfl hthird hthird') (subinterval hf hthird hthird' le_rfl)
  have hq := sub_pos.mpr (Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num) h.pos)
  rw [← sub_le_iff_le_add']
  refine hsub.trans ((le_inv_mul_iff₀ hq).mpr ?_)
  have hl : (∫ u in (0 : ℝ)..(1 / 3), f u) ≤ (2 / 3 : ℝ) ^ p * ∫ u in (0 : ℝ)..1, f u :=
    h.lower_third hm hi K
  linarith only [hupper, hsum, hl]

/-- The fixed physical angle estimate may fail on a null set. Scaling
by the aperture preserves that property on the tested subinterval. -/
theorem ae_fixed_angle {ε : ℝ} {P : ℝ → Prop} (hε : 0 < ε)
    (h : ∀ᵐ β ∂volume.restrict (Icc (ε / 4) ε), P β) :
    ∀ᵐ u ∂volume.restrict (Icc (1 / 3 : ℝ) 1), P (ε * u) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  have hshift := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hε.ne').ae h
  filter_upwards [hshift] with u hu
  intro hx
  apply hu
  rw [smul_eq_mul]
  exact ⟨by linarith only [hε, mul_le_mul_of_nonneg_left hx.1 hε.le],
    mul_le_of_le_one_right hε.le hx.2⟩

/-- Transfer the fixed-angle estimate to the full potential. V need not
be normalized. Pointwise domination of the table density by a multiple
of V suffices and the cost is integrated against V. -/
theorem AngleDensity.tail_cost {ε D L : ℝ} {V W : ℝ → ℝ} (h : AngleDensity ρ p)
    (hε : 0 < ε) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hm : MonotoneOn (fun u => H (ε * u)) (Ioc 0 1))
    (hi : IntervalIntegrable (fun u => ρ u * H (ε * u)) volume 0 1)
    (hj : IntervalIntegrable (fun u => V u * W (ε * u)) volume 0 1)
    (hn : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ V u ∧ ρ u ≤ D * V u ∧ 0 ≤ W (ε * u))
    (hu : ∀ᵐ β ∂volume.restrict (Icc (ε / 4) ε), H β ≤ K + L * W β) :
    (∫ u in (0 : ℝ)..1, ρ u * H (ε * u)) ≤
      K + angleCost p * (L * D) * ∫ u in (0 : ℝ)..1, V u * W (ε * u) := by
  rw [mul_assoc (angleCost p), ← intervalIntegral.integral_const_mul]
  refine h.tail_upper hm hi (hj.const_mul (L * D)) ?_ ?_
  · exact hn.mono fun _ hz => mul_nonneg (mul_nonneg hL hD) (mul_nonneg hz.1 hz.2.2)
  · have hρ : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ ρ u := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (ae_restrict_mem measurableSet_Ioo).mono h.nonneg
    have hs : Icc (1 / 3 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
    filter_upwards [ae_fixed_angle hε hu, ae_restrict_of_ae_restrict_of_subset hs hρ,
      ae_restrict_of_ae_restrict_of_subset hs hn] with u hh hu' hn'
    refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hh) hu').trans ?_
    refine (mul_le_mul_of_nonneg_right hn'.2.1 (mul_nonneg hL hn'.2.2)).trans_eq ?_
    ring

end UniqueCFT.Selection
end
