module

public import UniqueCFT.Geometry.Cone.Average
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The scalar angular cutoff, its level sets and its expression in null
coordinates. The degenerate vertical direction has zero angular measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set
open scoped Real

/-- Direction cosine in the interval from zero to one. -/
def z (θ : ℝ) := (1 + Real.cos θ) / 2

/-- Fraction of inverse length retained by a positive truncation. -/
def cut (ε θ : ℝ) := ε + (1 - ε) * z θ

theorem z_mem (θ : ℝ) : z θ ∈ Icc (0 : ℝ) 1 := by
  unfold z
  constructor
  · linarith [Real.neg_one_le_cos θ]
  · linarith [Real.cos_le_one θ]

theorem cut_mem {ε : ℝ} (hε : ε ≤ 1) (θ : ℝ) : cut ε θ ∈ Icc ε 1 := by
  unfold cut
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hε) (z_mem θ).1)
  · nlinarith [(z_mem θ).2]

theorem cut_mono (θ : ℝ) : Monotone (fun ε => cut ε θ) := by
  intro a b hab
  unfold cut
  nlinarith [(z_mem θ).2]

theorem cut_periodic (ε : ℝ) : Function.Periodic (cut ε) (2 * π) := by
  intro θ
  simp only [cut, z, Real.cos_add_two_pi]

@[fun_prop]
theorem continuous_z : Continuous z := by unfold z; fun_prop

@[fun_prop]
theorem continuous_cut (ε : ℝ) : Continuous (cut ε) := by unfold cut; fun_prop

/-- The exceptional angles form a countable set, irrespective of the
vertical reading assigned at an infinite length. -/
theorem z_pos_ae : ∀ᵐ θ ∂turn, 0 < z θ := by
  apply ae_restrict_of_ae
  have hset : {θ | ¬ 0 < z θ} ⊆ range (fun k : ℤ => π + k * (2 * π)) := by
    intro θ hθ
    have h : z θ = 0 := le_antisymm (not_lt.mp hθ) (z_mem θ).1
    unfold z at h
    exact Real.cos_eq_neg_one_iff.mp (by linarith)
  exact ae_iff.mpr (((countable_range _).mono hset).measure_zero volume)

/-- Direct rotation of the level indicator for any finite positive measure.
The same weak inequality appears on both sides, including possible atoms. -/
theorem cut_average {V : Type*} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {s φ : V → ℝ} (hs : Measurable s) (hφ : Measurable φ) (ε t : ℝ) :
    EqualMean (fun θ => μ.real {v | s v ≤ cut ε (θ - φ v) / t})
      (fun θ => μ.real {v | s v ≤ cut ε θ / t}) := by
  let A := {w : ℝ × V | s w.2 ≤ cut ε w.1 / t}
  have hA : MeasurableSet A := measurableSet_le (hs.comp measurable_snd)
    (((continuous_cut ε).measurable.comp measurable_fst).div_const t)
  have hB := hA.preimage ((measurable_fst.sub (hφ.comp measurable_snd)).prodMk measurable_snd)
  refine ⟨integrable_mass hB, integrable_mass hA, mean_mass_shift hA ?_ hφ⟩
  intro θ v
  change (s v ≤ cut ε (θ + 2 * π) / t) ↔ (s v ≤ cut ε θ / t)
  rw [cut_periodic ε θ]

/-- Angle of the rational parameterization of the null circle. -/
def phase (y : ℝ) := -(2 * Real.arctan y)

@[fun_prop]
theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

/-- Vertical diamond of height a. -/
def vertical (a y : ℝ) := (1 + y ^ 2) / a

/-- The quadratic inverse radius for a tilted upper vertex. Coordinates
are kᵥ = k⁰ + k¹, kₛ = k⁰ - k¹ and kₓ = k² in the spatial frame. -/
def tilted (ε t θ y : ℝ) : ℝ :=
  ((1 + ε) + (1 - ε) * Real.cos θ) / (2 * t) -
    2 * ((1 - ε) * Real.sin θ / (2 * t)) * y +
    ((1 + ε) - (1 - ε) * Real.cos θ) / (2 * t) * y ^ 2

/-- In the stereographic coordinate a tilt is a sample-dependent rotation
of the vertical scalar cutoff. -/
theorem tilted_eq {t : ℝ} (ht : 0 < t) (ε θ y : ℝ) :
    tilted ε t θ y = cut ε (θ - phase y) / t * (1 + y ^ 2) := by
  have h : 0 < 1 + y ^ 2 := by positivity
  have hcos : Real.cos (2 * Real.arctan y) = (1 - y ^ 2) / (1 + y ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  have hsin : Real.sin (2 * Real.arctan y) = 2 * y / (1 + y ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc,
      div_mul_div_comm, ← sq, Real.sq_sqrt h.le]
    ring
  unfold tilted cut z phase
  rw [sub_neg_eq_add, Real.cos_add, hcos, hsin]
  field_simp
  ring

end UniqueCFT.Geometry.Cone
end
