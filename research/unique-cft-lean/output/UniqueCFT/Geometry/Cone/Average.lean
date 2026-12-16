module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Angular averaging of a finite positive height measure. The rotation of
each sample may depend measurably on that sample. Fubini applies to the
joint level indicator before any regularity in the angle is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set
open scoped Real

/-- Unnormalized length on a full turn. -/
def turn : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

instance : IsFiniteMeasure turn := by
  unfold turn
  infer_instance

/-- The uniform angular mean. -/
def mean (f : ℝ → ℝ) : ℝ := (∫ θ, f θ ∂turn) / (2 * π)

/-- The length of a full turn is positive. -/
theorem turn_pos : 0 < 2 * π := by positivity

/-- The normalization gives a probability average. -/
theorem turn_integral_const (b : ℝ) : (∫ _θ, b ∂turn) = 2 * π * b := by
  rw [turn, setIntegral_const, Real.volume_real_Ioc_of_le turn_pos.le, sub_zero, smul_eq_mul]

/-- Translation of an angular reading leaves its integral unchanged. -/
theorem integral_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (φ : ℝ) :
    (∫ θ, f (θ - φ) ∂turn) = ∫ θ, f θ ∂turn := by
  rw [turn, ← intervalIntegral.integral_of_le turn_pos.le,
    ← intervalIntegral.integral_of_le turn_pos.le, intervalIntegral.integral_comp_sub_right]
  convert hf.intervalIntegral_add_eq (0 - φ) 0 using 1 <;> ring_nf

/-- An equality of finite angular averages records the two integrability
conditions as well as the numerical identity. -/
structure EqualMean (f g : ℝ → ℝ) : Prop where
  left : Integrable f turn
  right : Integrable g turn
  eq : mean f = mean g

/-- A common intercept cancels when passing from masses to readings. -/
theorem EqualMean.const_sub {f g : ℝ → ℝ} (h : EqualMean f g) (b : ℝ) :
    EqualMean (fun θ => b - f θ) (fun θ => b - g θ) := by
  refine ⟨(integrable_const b).sub h.left, (integrable_const b).sub h.right, ?_⟩
  have he := (div_left_inj₀ turn_pos.ne').mp h.eq
  unfold mean
  rw [integral_sub (integrable_const b) h.left, integral_sub (integrable_const b) h.right, he]

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsFiniteMeasure μ]

/-- Real-valued mass of each angular section. -/
def mass (μ : Measure V) (A : Set (ℝ × V)) (θ : ℝ) : ℝ :=
  μ.real (Prod.mk θ ⁻¹' A)

/-- Slices of a measurable subset have integrable mass on a full turn. -/
theorem integrable_mass {A : Set (ℝ × V)} (hA : MeasurableSet A) :
    Integrable (mass μ A) turn := by
  have hm : Measurable (mass μ A) := (measurable_measure_prodMk_left hA).ennreal_toReal
  apply Integrable.mono' (integrable_const (μ.real univ)) hm.aestronglyMeasurable
  filter_upwards with θ
  rw [mass, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

private theorem integral_mass {A : Set (ℝ × V)} (hA : MeasurableSet A) :
    (∫ θ, mass μ A θ ∂turn) =
      ∫ v, ∫ θ, A.indicator (fun _ => (1 : ℝ)) (θ, v) ∂turn ∂μ := by
  have hi : Integrable (A.indicator (fun _ => (1 : ℝ))) (turn.prod μ) :=
    (integrable_const 1).indicator hA
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with θ
  change mass μ A θ = ∫ v, (Prod.mk θ ⁻¹' A).indicator (fun _ => (1 : ℝ)) v ∂μ
  rw [integral_indicator (measurable_prodMk_left hA),
    setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- The rotation can depend on the point of the source measure. No
invariance of the source itself is used. -/
theorem mean_mass_shift {A : Set (ℝ × V)} {φ : V → ℝ}
    (hA : MeasurableSet A)
    (hper : ∀ θ v, (θ + 2 * π, v) ∈ A ↔ (θ, v) ∈ A)
    (hφ : Measurable φ) :
    mean (mass μ {w : ℝ × V | (w.1 - φ w.2, w.2) ∈ A}) = mean (mass μ A) := by
  let B := {w : ℝ × V | (w.1 - φ w.2, w.2) ∈ A}
  have hB : MeasurableSet B :=
    hA.preimage ((measurable_fst.sub (hφ.comp measurable_snd)).prodMk measurable_snd)
  unfold mean
  rw [integral_mass hB, integral_mass hA]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  let f := fun θ => A.indicator (fun _ => (1 : ℝ)) (θ, v)
  have hf : Function.Periodic f (2 * π) := by
    intro θ
    by_cases h : (θ, v) ∈ A
    · exact (indicator_of_mem ((hper θ v).mpr h) _).trans (indicator_of_mem h (fun _ => (1 : ℝ))).symm
    · exact (indicator_of_notMem (mt (hper θ v).mp h) _).trans (indicator_of_notMem h _).symm
  exact integral_shift hf (φ v)

end UniqueCFT.Geometry.Cone
end
