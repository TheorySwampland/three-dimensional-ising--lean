module

public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-! A nonzero measure dominated by both laws gives a universal bound on
the squared difference of means in terms of the two variances. Tests
with arbitrarily large ratios therefore separate the laws. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation

open MeasureTheory ProbabilityTheory

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- On the common part of two laws, the two centered readings differ
by the constant difference of means. -/
theorem overlap_bound {μ ν ρ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ρ ≤ μ) (hν : ρ ≤ ν) {f : Z → ℝ} (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    ρ.real Set.univ * ((∫ z, f z ∂ν) - (∫ z, f z ∂μ)) ^ 2 ≤
      2 * (variance f μ + variance f ν) := by
  have := isFiniteMeasure_of_le μ hμ
  let a := ∫ z, f z ∂μ
  let b := ∫ z, f z ∂ν
  have ha : Integrable (fun z => (f z - a) ^ 2) μ := (hf.sub (memLp_const a)).integrable_sq
  have hb : Integrable (fun z => (f z - b) ^ 2) ν := (hg.sub (memLp_const b)).integrable_sq
  rw [variance_eq_integral hf.aemeasurable, variance_eq_integral hg.aemeasurable]
  calc
    _ = ∫ _ : Z, (b - a) ^ 2 ∂ρ := by rw [integral_const, smul_eq_mul]
    _ ≤ ∫ z, 2 * ((f z - a) ^ 2 + (f z - b) ^ 2) ∂ρ := by
      apply integral_mono (integrable_const _)
        (((ha.mono_measure hμ).add (hb.mono_measure hν)).const_mul 2)
      intro z
      change (b - a) ^ 2 ≤ 2 * ((f z - a) ^ 2 + (f z - b) ^ 2)
      nlinarith only [sq_nonneg (2 * f z - a - b)]
    _ = 2 * ((∫ z, (f z - a) ^ 2 ∂ρ) + (∫ z, (f z - b) ^ 2 ∂ρ)) := by
      rw [integral_const_mul, integral_add (ha.mono_measure hμ) (hb.mono_measure hν)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (integral_mono_measure hμ (Filter.Eventually.of_forall fun _ => sq_nonneg _) ha)
      (integral_mono_measure hν (Filter.Eventually.of_forall fun _ => sq_nonneg _) hb)) zero_le_two

/-- The test may depend on the requested variance ratio. Mutual
singularity supplies a measurable event distinguishing the two laws. -/
theorem singular_of_tests (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → Z}
    (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ M : ℝ, 0 ≤ M → ∃ f : Z → ℝ, Measurable f ∧ MemLp (f ∘ X) 2 P ∧
      MemLp (f ∘ Y) 2 P ∧ M * (variance (f ∘ X) P + variance (f ∘ Y) P) <
        ((∫ w, f (Y w) ∂P) - (∫ w, f (X w) ∂P)) ^ 2) :
    (P.map X).MutuallySingular (P.map Y) := by
  apply Measure.mutuallySingular_of_disjoint
  intro ρ hρX hρY
  by_cases hρ : ρ = 0
  · exact le_bot_iff.mpr hρ
  have := isFiniteMeasure_of_le _ hρX
  have : NeZero ρ := ⟨hρ⟩
  have hp : 0 < ρ.real Set.univ := measureReal_univ_pos
  obtain ⟨f,hf,hfx,hfy,hgap⟩ := h (2 / ρ.real Set.univ) (div_nonneg zero_le_two hp.le)
  have hb := overlap_bound hρX hρY
    ((memLp_map_measure_iff hf.aestronglyMeasurable hX.aemeasurable).mpr hfx)
    ((memLp_map_measure_iff hf.aestronglyMeasurable hY.aemeasurable).mpr hfy)
  rw [variance_map hf.aemeasurable hX.aemeasurable,
    variance_map hf.aemeasurable hY.aemeasurable,
    integral_map hY.aemeasurable hf.aestronglyMeasurable,
    integral_map hX.aemeasurable hf.aestronglyMeasurable] at hb
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp, mul_comm _ (ρ.real Set.univ)] at hgap
  exact (hgap.not_ge hb).elim

end StressTensor.IsingIII.Deformation
