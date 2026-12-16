module

public import UniqueCFT.Selection.FiniteArm.Error

/-!
# Compact interval and series of nonnegative arm costs

Time is always integrated against the logarithmic kernel. The geometric
parameter is integrated against unnormalized Lebesgue measure.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop

variable {α B D a b : ℝ} {G : ℝ → ℝ}

theorem Budget.mean (h : Budget α B G) : MeanBound α G B :=
  ⟨by simpa only [Weighted,zero_add] using h.integrable,
    by simpa only [smooth,zero_add] using h.bound⟩

theorem MeanBound.budget (h : MeanBound α G B) (hα : 0 < α)
    (hm : Measurable G) (hn : ∀ s, 0 ≤ G s) : Budget α B G :=
  ⟨hα,hm,hn,by simpa only [Weighted,zero_add] using h.integrable,
    by simpa only [smooth,zero_add] using h.upper⟩

theorem Budget.relax (h : Budget α B G) (hd : B ≤ D) : Budget α D G :=
  ⟨h.positive,h.measurable,h.nonneg,h.integrable,h.bound.trans hd⟩

theorem Budget.shift (h : Budget α B G) (c : ℝ) : Budget α (shiftCost α c * B) (shifted G c) :=
  MeanBound.budget ⟨h.integrable_shifted c, h.shifted_le c⟩ h.positive
    (h.measurable.comp (measurable_const.add measurable_id)) (fun _ => h.nonneg _)

/-- Integrate a uniform budget over the auxiliary bounded radius.
Joint integrability is part of the conclusion. -/
theorem Budget.interval {F : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hm : Measurable (Function.uncurry F)) (h : ∀ x ∈ Icc a b, Budget α B (F x)) :
    Integrable (fun z : ℝ × ℝ => timeKernel α z.2 * F z.1 z.2)
      ((volume.restrict (Ioc a b)).prod volume) ∧
    Budget α ((b-a)*B) (fun s => ∫ x in a..b, F x s) := by
  have hα := (h a ⟨le_rfl,hab⟩).positive
  let f (x s : ℝ) := timeKernel α s * F x s
  have hp (x : ℝ) (hx : x ∈ Icc a b) (s : ℝ) : 0 ≤ f x s :=
    mul_nonneg (timeKernel_nonneg hα s) ((h x hx).nonneg s)
  have hf : Measurable (Function.uncurry f) :=
    ((measurable_kernel _).comp measurable_snd).mul hm
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (h x ⟨hx.1.le,hx.2⟩).mean.integrable
    · refine (integrable_const B).mono'
        (hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Icc a b := ⟨hx.1.le,hx.2⟩
      simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hp x hx' _),
        Real.norm_of_nonneg (integral_nonneg (hp x hx'))]
      exact (h x hx').mean.upper
  refine ⟨hi,MeanBound.budget ⟨?_,?_⟩ hα ?_ ?_⟩
  · simpa only [Function.uncurry_apply_pair,f,intervalIntegral.integral_of_le hab,
      integral_const_mul] using hi.integral_prod_right
  · have hu := intervalIntegral.integral_mono_on hab
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi.integral_prod_left)
      intervalIntegrable_const (fun x hx => (h x hx).mean.upper)
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hab] at hu
    have he := integral_integral_swap (f := f) hi
    simp only [Function.uncurry_apply_pair] at hu
    simp only [f,integral_const_mul] at he
    simp only [intervalIntegral.integral_of_le hab]
    exact he.symm.le.trans hu
  · simp only [intervalIntegral.integral_of_le hab]
    exact hm.stronglyMeasurable.integral_prod_left.measurable
  · exact fun _ => intervalIntegral.integral_nonneg hab (fun x hx => (h x hx).nonneg _)

/-- A summable envelope of nonnegative costs gives a measurable time
profile. The actual pointwise series converges almost everywhere. -/
theorem Budget.series {F : ℕ → ℝ → ℝ} {w : ℕ → ℝ} (h : ∀ j, Budget α (w j) (F j))
    (hs : HasSum w B) :
    (∀ᵐ s : ℝ, Summable fun j => F j s) ∧ Budget α B (fun s => ∑' j, F j s) := by
  let f (j : ℕ) (s : ℝ) := timeKernel α s * F j s
  have hα := (h 0).positive
  have hm (j : ℕ) : Measurable (f j) := (measurable_kernel _).mul (h j).measurable
  have hp (j : ℕ) (s : ℝ) : 0 ≤ f j s :=
    mul_nonneg (timeKernel_nonneg hα _) ((h j).nonneg _)
  obtain ⟨ha,hi,hu⟩ := integrate_series hm (fun j => (h j).mean.integrable) hp
    (fun j => (h j).mean.upper) hs
  have he (s : ℝ) : ∑' j, f j s = timeKernel α s * ∑' j, F j s := tsum_mul_left
  simp only [he] at hi hu
  refine ⟨?_,MeanBound.budget ⟨hi,hu⟩ hα (Measurable.tsum fun j => (h j).measurable)
    (fun s => tsum_nonneg fun j => (h j).nonneg s)⟩
  filter_upwards [ha] with s hs'
  have hpos : 0 < timeKernel α s := mul_pos (half_pos hα) (exp_pos _)
  simpa only [f,← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul] using
    hs'.mul_left (timeKernel α s)⁻¹

theorem Budget.one_add (h : Budget α B G) : Budget α (1+B) (fun s => 1+G s) := by
  have hu : MeanBound α (fun _ => 1) 1 := by
    constructor
    · simpa only [mul_one] using kernel_integrable h.positive
    · simp only [mul_one,kernel_mass h.positive,le_refl]
  exact (hu.add h.mean).budget h.positive (measurable_const.add h.measurable)
    (fun s => add_nonneg zero_le_one (h.nonneg s))

end UniqueCFT.Selection.FiniteArm
end
