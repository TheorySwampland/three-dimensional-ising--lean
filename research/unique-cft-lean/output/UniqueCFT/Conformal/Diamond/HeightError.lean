module

public import UniqueCFT.Conformal.Diamond.HeightIntegral

/-! Comparison of logarithmic averaging with a linear truncated moment.
The truncation uses only the vertical height and is common to the entire
patch of boost directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → ℝ} {c M t q q₀ : ℝ}

/-- A bounded directional reading on a truncated height interval. -/
theorem integrable_height_cut (hf : Measurable f) (hg : Measurable g)
    (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, |f ω| ≤ M * g ω) (t : ℝ) :
    Integrable ({ω | g ω < t}.indicator f) μ := by
  refine (integrable_const (M * |t|)).mono'
    ((hf.indicator (measurableSet_lt hg measurable_const)).aestronglyMeasurable) ?_
  filter_upwards [h] with ω hω
  rw [Real.norm_eq_abs]
  by_cases ht : g ω < t
  · rw [indicator_of_mem (show ω ∈ {ω | g ω < t} from ht)]
    exact hω.trans (mul_le_mul_of_nonneg_left (ht.le.trans (le_abs_self t)) hM)
  · rw [indicator_of_notMem (show ω ∉ {ω | g ω < t} from ht), abs_zero]
    positivity

omit [MeasurableSpace Ω] in
private theorem cut_error (hc : 0 < c) (hM : 0 < M) (ht : c < t)
    {ω : Ω} (hω : 0 ≤ f ω ∧ f ω ≤ M * g ω) :
    ‖{ω | g ω < t}.indicator f ω - tailLength c (M*t) (f ω)‖ ≤
      c + {ω | t ≤ g ω}.indicator (fun _ => M*t) ω := by
  rw [Real.norm_eq_abs]
  have ht' := hc.trans ht
  rcases lt_or_ge (g ω) t with hlt | hge
  · rw [indicator_of_mem (show ω ∈ {ω | g ω < t} from hlt),
      indicator_of_notMem (show ω ∉ {ω | t ≤ g ω} from hlt.not_ge), add_zero,
      tailLength, min_eq_right (hω.2.trans (mul_le_mul_of_nonneg_left hlt.le hM.le))]
    have hu : max (f ω - c) 0 ≤ f ω := max_le (sub_le_self _ hc.le) hω.1
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_comm.mp (le_max_left _ _)
  · rw [indicator_of_notMem (show ω ∉ {ω | g ω < t} from hge.not_gt),
      indicator_of_mem (show ω ∈ {ω | t ≤ g ω} from hge), zero_sub, abs_neg, tailLength,
      abs_of_nonneg (le_max_right _ _)]
    exact le_trans (max_le (le_trans (sub_le_self _ hc.le) (min_le_left _ _))
      (mul_pos hM ht').le) (le_add_of_nonneg_left hc.le)

/-- The error is bounded independently of the upper cutoff, even if
the height measure charges a nonvertical threshold surface. -/
theorem height_cut_bound (hf : Measurable f) (hg : Measurable g)
    (hc : 0 < c) (hM : 0 < M)
    (hfq : ∀ s, c < s → μ.real {ω | s ≤ f ω} = q / s)
    (hgq : ∀ s, c < s → μ.real {ω | s ≤ g ω} = q₀ / s)
    (h : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ M * g ω) (ht : c < t) (ht' : c ≤ M * t) :
    |(∫ ω in {ω | g ω < t}, f ω ∂μ) - q * Real.log (M * t / c)| ≤
      μ.real univ * c + M * q₀ := by
  have hi := integrable_height_cut hf hg hM.le
    (h.mono fun _ hω => (abs_of_nonneg hω.1).le.trans hω.2) t
  have hj := integrable_tailLength (μ := μ) hf hc.le (hc.le.trans ht')
  have hk : Integrable ({ω | t ≤ g ω}.indicator (fun _ => M*t)) μ :=
    (integrable_const _).indicator (measurableSet_le measurable_const hg)
  rw [← integral_tailLength_of_homogeneous hf hc ht' hfq,
    ← integral_indicator (measurableSet_lt hg measurable_const), ← integral_sub hi hj,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const c).add hk)
    (h.mono fun _ hω => cut_error hc hM ht hω)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const c) hk, integral_const, integral_indicator_const _
    (measurableSet_le measurable_const hg), hgq t ht, smul_eq_mul, smul_eq_mul]
  have ht₀ := hc.trans ht
  apply le_of_eq
  field_simp

end UniqueCFT.Diamond
end
