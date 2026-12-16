module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Between a small and a large angular average, control a reading at
any angle in the lower third of the large scale but above the small one.
A dilation in the pure-power part of the angular density proves the
estimate for arbitrary monotone readings, including those with jumps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set
open scoped Interval

/-- The scale-independent angular density on the unit interval.
Only its lower half is required to have a particular shape. -/
structure AngleDensity (ρ : ℝ → ℝ) (p : ℝ) : Prop where
  pos : 0 < p
  nonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ u
  integrable : IntervalIntegrable ρ volume 0 1
  mass : (∫ u in (0 : ℝ)..1, ρ u) = 1
  power : ∃ c : ℝ, ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ρ u = c * u ^ (p - 1)

/-- A reading at aperture d averaged over the angular density. -/
def angleAverage (ρ H : ℝ → ℝ) (d : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, ρ u * H (d * u)

/-- The dilation cost in the pure-power portion of the density. -/
def angleCost (p : ℝ) : ℝ := (1 - (2 / 3 : ℝ) ^ p)⁻¹

variable {ρ H : ℝ → ℝ} {p ε η β : ℝ}

theorem angleCost_pos (hp : 0 < p) : 0 < angleCost p :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hp))

/-- Angular monotonicity passes to the table averages. -/
theorem AngleDensity.average_mono (h : AngleDensity ρ p)
    (hH : MonotoneOn H (Ioi 0)) (hε : 0 < ε) (hη : ε ≤ η)
    (hi : IntervalIntegrable (fun u => ρ u * H (ε * u)) volume 0 1)
    (hj : IntervalIntegrable (fun u => ρ u * H (η * u)) volume 0 1) :
    angleAverage ρ H ε ≤ angleAverage ρ H η := by
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi hj
  intro u hu
  exact mul_le_mul_of_nonneg_left
    (hH (mul_pos hε hu.1) (mul_pos (hε.trans_le hη) hu.1)
      (mul_le_mul_of_nonneg_right hη hu.1.le)) (h.nonneg u hu)

/-- The pushforward of the density from the lower third to the lower
half is exactly a fixed fraction of the original density. -/
theorem AngleDensity.rescale (h : AngleDensity ρ p)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    2 / 3 * ρ (2 / 3 * u) = (2 / 3 : ℝ) ^ p * ρ u := by
  obtain ⟨c, hc⟩ := h.power
  have hu' : 2 / 3 * u ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨mul_pos (by norm_num) hu.1, by linarith only [hu.2]⟩
  rw [hc _ hu', hc _ hu, Real.mul_rpow (by norm_num) hu.1.le,
    Real.rpow_sub_one (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  ring

private theorem left_part {f : ℝ → ℝ} {u : ℝ} (hi : IntervalIntegrable f volume 0 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume 0 u := by
  apply hi.mono_set
  rw [uIcc_of_le hu.1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl hu.2

private theorem right_part {f : ℝ → ℝ} {u : ℝ} (hi : IntervalIntegrable f volume 0 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume u 1 := by
  apply hi.mono_set
  rw [uIcc_of_le hu.2, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hu.1 le_rfl

/-- Weighted deficit relative to the fixed physical angle β. -/
private def deficit (ρ H : ℝ → ℝ) (β d u : ℝ) := ρ u * H β - ρ u * H (d * u)

private theorem AngleDensity.deficit_eq (h : AngleDensity ρ p)
    (hi : IntervalIntegrable (fun u => ρ u * H (ε * u)) volume 0 1) :
    (∫ u in (0 : ℝ)..1, deficit ρ H β ε u) = H β - angleAverage ρ H ε := by
  unfold deficit angleAverage
  rw [intervalIntegral.integral_sub (h.integrable.mul_const _) hi,
    intervalIntegral.integral_mul_const, h.mass, one_mul]

private theorem AngleDensity.deficit_comp (h : AngleDensity ρ p)
    (hH : MonotoneOn H (Ioi 0)) (hε : 0 < ε) (hβ : ε ≤ β) (hη : β ≤ η / 3)
    (hi : IntervalIntegrable (fun u => ρ u * H (ε * u)) volume 0 1)
    (hj : IntervalIntegrable (fun u => ρ u * H (η * u)) volume 0 1) :
    H β - angleAverage ρ H η ≤ (2 / 3 : ℝ) ^ p * (H β - angleAverage ρ H ε) := by
  let f := deficit ρ H β ε
  let g := deficit ρ H β η
  have hβ' : 0 < β := hε.trans_le hβ
  have hη' : 0 < η := by linarith only [hβ', hη]
  have hf : IntervalIntegrable f volume 0 1 := (h.integrable.mul_const (H β)).sub hi
  have hg : IntervalIntegrable g volume 0 1 := (h.integrable.mul_const (H β)).sub hj
  have hthird : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hq : 0 ≤ (2 / 3 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
  have hgs : (∫ u in (1 / 3 : ℝ)..1, g u) ≤ 0 := by
    have haux := intervalIntegral.integral_mono_on_of_le_Ioo hthird.2
      (right_part hg hthird) (intervalIntegrable_const (c := (0 : ℝ))) (by
        intro u hu
        have hu' : 0 < u := hthird.1.trans_lt hu.1
        have harg : β ≤ η * u := by
          linarith only [hη, mul_le_mul_of_nonneg_left hu.1.le hη'.le]
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hH hβ' (mul_pos hη' hu') harg)
          (h.nonneg u ⟨hu', hu.2⟩)))
    simpa using haux
  have hfs : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, f u := by
    have haux := intervalIntegral.integral_mono_on_of_le_Ioo hhalf.2
      (intervalIntegrable_const (c := (0 : ℝ))) (right_part hf hhalf) (by
        intro u hu
        have hu' : 0 < u := hhalf.1.trans_lt hu.1
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (hH (mul_pos hε hu') hβ' ((mul_le_of_le_one_right hε.le hu.2.le).trans hβ))
          (h.nonneg u ⟨hu', hu.2⟩)))
    simpa using haux
  have hint : IntervalIntegrable (fun u => g (2 / 3 * u)) volume 0 (1 / 2) := by
    convert (left_part hg hthird).comp_mul_left (c := (2 / 3 : ℝ)) using 1 <;> norm_num
  have hlower := intervalIntegral.integral_mono_on_of_le_Ioo hhalf.1
    (hint.const_mul (2 / 3)) ((left_part hf hhalf).const_mul ((2 / 3 : ℝ) ^ p)) (by
      intro u hu
      have hu' := h.nonneg u ⟨hu.1, hu.2.trans_le hhalf.2⟩
      have harg : ε * u ≤ η * (2 / 3 * u) := by
        have hbase : ε ≤ η * (2 / 3) := by linarith only [hβ, hη, hη']
        exact (mul_le_mul_of_nonneg_right hbase hu.1.le).trans_eq (mul_assoc _ _ _)
      have hread := hH (mul_pos hε hu.1) (mul_pos hη' (mul_pos (by norm_num) hu.1)) harg
      change 2 / 3 * (ρ _ * _ - ρ _ * _) ≤ _ * (ρ _ * _ - ρ _ * _)
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h.rescale hu, mul_sub,
        ← mul_assoc _ (ρ u) (H β), ← mul_assoc _ (ρ u) (H (ε * u))]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hread (mul_nonneg hq hu')) _)
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero,
    show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num,
    intervalIntegral.integral_const_mul] at hlower
  rw [← h.deficit_eq hj, ← h.deficit_eq hi,
    ← intervalIntegral.integral_add_adjacent_intervals (left_part hg hthird) (right_part hg hthird),
    ← intervalIntegral.integral_add_adjacent_intervals (left_part hf hhalf) (right_part hf hhalf)]
  exact (add_le_of_nonpos_right hgs).trans
    (hlower.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hfs) hq))

/-- Compare a physical reading at any angle above ε and at most η/3 with
the two smoothed tables. No continuity of the reading or lower bound at
angle zero is required. -/
theorem AngleDensity.compare (h : AngleDensity ρ p)
    (hH : MonotoneOn H (Ioi 0)) (hε : 0 < ε) (hβ : ε ≤ β) (hη : β ≤ η / 3)
    (hi : IntervalIntegrable (fun u => ρ u * H (ε * u)) volume 0 1)
    (hj : IntervalIntegrable (fun u => ρ u * H (η * u)) volume 0 1) :
    0 ≤ H β - angleAverage ρ H ε ∧ H β - angleAverage ρ H ε ≤
      angleCost p * (angleAverage ρ H η - angleAverage ρ H ε) := by
  have hq := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) h.pos
  constructor
  · have haux := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      hi (h.integrable.mul_const (H β)) (by
        intro u hu
        exact mul_le_mul_of_nonneg_left
          (hH (mul_pos hε hu.1) (hε.trans_le hβ)
            ((mul_le_of_le_one_right hε.le hu.2.le).trans hβ))
          (h.nonneg _ hu))
    rw [intervalIntegral.integral_mul_const, h.mass, one_mul] at haux
    exact sub_nonneg.mpr haux
  · unfold angleCost
    apply (le_inv_mul_iff₀ (sub_pos.mpr hq)).mpr
    linarith only [h.deficit_comp hH hε hβ hη hi hj]

/-- Local monotonicity up to the larger scale is enough. -/
theorem AngleDensity.compare_on (h : AngleDensity ρ p)
    (hH : MonotoneOn H (Ioc 0 η)) (hε : 0 < ε) (hβ : ε ≤ β) (hη : β ≤ η / 3)
    (hi : IntervalIntegrable (fun u => ρ u * H (ε * u)) volume 0 1)
    (hj : IntervalIntegrable (fun u => ρ u * H (η * u)) volume 0 1) :
    0 ≤ H β - angleAverage ρ H ε ∧ H β - angleAverage ρ H ε ≤
      angleCost p * (angleAverage ρ H η - angleAverage ρ H ε) := by
  let G (x : ℝ) := H (min x η)
  have hp : 0 < η := by linarith only [hε, hβ, hη]
  have hm : MonotoneOn G (Ioi 0) := by
    intro x hx y hy hxy
    exact hH ⟨lt_min hx hp, min_le_right _ _⟩ ⟨lt_min hy hp, min_le_right _ _⟩
      (min_le_min_right _ hxy)
  have heq (d : ℝ) (hd : 0 < d) (hd' : d ≤ η) :
      EqOn (fun u => ρ u * H (d * u)) (fun u => ρ u * G (d * u)) (uIoo 0 1) := by
    rw [uIoo_of_lt zero_lt_one]
    intro u hu
    dsimp [G]
    rw [min_eq_left ((mul_le_of_le_one_right hd.le hu.2.le).trans hd')]
  have he := heq ε hε (by linarith only [hβ, hη, hp])
  have hl := heq η hp le_rfl
  have hread := h.compare hm hε hβ hη (hi.congr_uIoo he) (hj.congr_uIoo hl)
  unfold angleAverage at hread
  rw [← intervalIntegral.integral_congr_uIoo he, ← intervalIntegral.integral_congr_uIoo hl,
    show G β = H β by unfold G; rw [min_eq_left (show β ≤ η by linarith only [hη, hp])] ] at hread
  exact hread

/-- An arbitrary probability law for the physical angle is allowed.
It suffices to be supported between the fine scale and one third of the
coarse scale. -/
theorem AngleDensity.compare_window {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → ℝ} (h : AngleDensity ρ p)
    (hH : MonotoneOn H (Ioc 0 η)) (hε : 0 < ε)
    (hb : ∀ᵐ z ∂μ, ε ≤ b z ∧ b z ≤ η / 3)
    (hi : IntervalIntegrable (fun u => ρ u * H (ε * u)) volume 0 1)
    (hj : IntervalIntegrable (fun u => ρ u * H (η * u)) volume 0 1)
    (hw : Integrable (fun z => H (b z)) μ) :
    |(∫ z, H (b z) ∂μ) - angleAverage ρ H ε| ≤
      angleCost p * (angleAverage ρ H η - angleAverage ρ H ε) := by
  have hsub := hw.sub (integrable_const (angleAverage ρ H ε))
  have he := integral_mono_ae hsub.abs
    (integrable_const (angleCost p * (angleAverage ρ H η - angleAverage ρ H ε))) (by
      filter_upwards [hb] with z hz
      obtain ⟨hz₀, hz₁⟩ := h.compare_on hH hε hz.1 hz.2 hi hj
      exact (abs_of_nonneg hz₀).le.trans hz₁)
  have hle := abs_integral_le_integral_abs.trans he
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hw (integrable_const _)] at hle
  simpa using hle

end UniqueCFT.Selection
end
