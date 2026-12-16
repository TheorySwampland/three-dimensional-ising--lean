module

public import UniqueCFT.Geometry.LoopAverage
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Basic.Real.Sign

/-! Measurability and boundedness needed only at a fixed mesh and on
the current test law. No uniform constant across scales is asserted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open MeasureTheory Filter Set

structure Observed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ᵐ x ∂μ, |f x| ≤ C

namespace Observed

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

theorem const (μ : Measure Ω) (c : ℝ) : Observed μ (fun _ => c) :=
  ⟨measurable_const, |c|, Eventually.of_forall fun _ => le_rfl⟩

theorem nonneg_bound (h : Observed μ f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |f x| ≤ C := by
  obtain ⟨C, hc⟩ := h.bounded
  exact ⟨max C 0, le_max_right _ _, hc.mono fun _ hx => hx.trans (le_max_left _ _)⟩

theorem add (hf : Observed μ f) (hg : Observed μ g) : Observed μ (fun x => f x + g x) := by
  obtain ⟨C, hc⟩ := hf.bounded
  obtain ⟨D, hd⟩ := hg.bounded
  exact ⟨hf.measurable.add hg.measurable, C + D,
    (hc.and hd).mono fun _ h => (abs_add_le _ _).trans (add_le_add h.1 h.2)⟩

theorem sub (hf : Observed μ f) (hg : Observed μ g) : Observed μ (fun x => f x - g x) := by
  obtain ⟨C, hc⟩ := hf.bounded
  obtain ⟨D, hd⟩ := hg.bounded
  exact ⟨hf.measurable.sub hg.measurable, C + D,
    (hc.and hd).mono fun _ h => (abs_sub _ _).trans (add_le_add h.1 h.2)⟩

theorem mul (hf : Observed μ f) (hg : Observed μ g) : Observed μ (fun x => f x * g x) := by
  obtain ⟨C, hc, hf'⟩ := hf.nonneg_bound
  obtain ⟨D, hd⟩ := hg.bounded
  refine ⟨hf.measurable.mul hg.measurable, C * D, ?_⟩
  filter_upwards [hf', hd] with x hx hy
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hc

theorem neg (hf : Observed μ f) : Observed μ (fun x => -f x) :=
  ⟨hf.measurable.neg, by simpa only [abs_neg] using hf.bounded⟩

theorem absolute (hf : Observed μ f) : Observed μ (fun x => |f x|) :=
  ⟨continuous_abs.measurable.comp hf.measurable, by simpa only [abs_abs] using hf.bounded⟩

theorem sign (hf : Observed μ f) : Observed μ (fun x => Real.sign (f x)) := by
  constructor
  · unfold Real.sign
    exact Measurable.ite (measurableSet_lt hf.measurable measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const
        measurable_const)
  refine ⟨1, Eventually.of_forall fun x => ?_⟩
  rcases Real.sign_apply_eq (f x) with h | h | h <;> rw [h] <;> norm_num

theorem half (hf : Observed μ f) : Observed μ (fun x => f x / 2) := by
  simpa only [div_eq_mul_inv] using hf.mul (const μ (2 : ℝ)⁻¹)

theorem integrable [IsFiniteMeasure μ] (hf : Observed μ f) : Integrable f μ := by
  obtain ⟨C, hc⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs])

theorem tested [IsFiniteMeasure μ] (hf : Observed μ f) : Tested μ f (∫ x, f x ∂μ) :=
  ⟨hf.integrable, rfl⟩

/-- Integrate a uniformly bounded family over a measurable moving
positive angular interval. The interval is empty for negative cutoffs. -/
theorem window {H : Ω → ℝ → ℝ} (hf : Observed μ f)
    (hm : Measurable (Function.uncurry H))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ∀ t, |H x t| ≤ C) :
    Observed μ (fun x => ∫ t in Ioc 0 (f x), H x t) := by
  constructor
  · let A := {p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ f p.1}
    have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hf.measurable.comp measurable_fst))
    have he (x : Ω) : (∫ t in Ioc 0 (f x), H x t) =
        ∫ t, A.indicator (Function.uncurry H) (x, t) := by
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    simp_rw [he]
    have hg : Measurable (Function.uncurry (fun x t => A.indicator (Function.uncurry H) (x,t))) :=
      hm.indicator ha
    exact hg.stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨C, hc, hC⟩ := hb
  obtain ⟨D, hd, hD⟩ := hf.nonneg_bound
  refine ⟨D * C, ?_⟩
  filter_upwards [hC, hD] with x hx hy
  rw [← Real.norm_eq_abs]
  have hu := norm_integral_le_of_norm_le (f := H x) (μ := volume.restrict (Ioc 0 (f x)))
    (integrable_const C) (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hx t)
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, smul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (max_le ((le_abs_self _).trans hy) hd) hc)

end Observed
end UniqueCFT.Geometry
end
