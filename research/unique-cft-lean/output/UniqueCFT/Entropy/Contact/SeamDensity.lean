module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! A density correction replaces an exterior conditional law by the
conditional law given only the reference ring. The real weight q is
the reciprocal of the conditional density ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {V E R m n : MeasurableSpace α} {m₀ : MeasurableSpace α}

/-- Inserting q lets an observer outside the update region predict any
bounded reading on the reference window from the intervening ring. -/
def Reference (μ : Measure α) (mV mout mring : MeasurableSpace α) (q : α → ℝ) : Prop :=
  ∀ G : α → ℝ, AEStronglyMeasurable[mV] G μ → (∃ K : ℝ, ∀ᵐ ω ∂μ, |G ω| ≤ K) →
    μ[(fun ω => G ω * q ω) | mout] =ᵐ[μ] μ[G | mring]

/-- A bounded observable belonging to a record, modulo null sets of the
original probability measure. -/
structure RecordBound (μ : Measure α) (m : MeasurableSpace α) (f : α → ℝ) : Prop where
  measurable : AEStronglyMeasurable[m] f μ
  bound : ∃ K : ℝ, ∀ᵐ ω ∂μ, |f ω| ≤ K

variable {μ : Measure α} {q f g : α → ℝ}

namespace RecordBound

theorem mono (h : RecordBound μ m f) (hm : m ≤ n) : RecordBound μ n f :=
  ⟨h.measurable.mono hm, h.bound⟩

theorem of_bounds (hm : AEStronglyMeasurable[m] q μ)
    (hb : ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂μ, 1 / K ≤ q ω ∧ q ω ≤ K) : RecordBound μ m q := by
  obtain ⟨K, hK, hk⟩ := hb
  refine ⟨hm, K, ?_⟩
  filter_upwards [hk] with x hx
  exact (abs_of_nonneg ((one_div_pos.mpr hK).le.trans hx.1)).le.trans hx.2

theorem mul (hf : RecordBound μ m f) (hg : RecordBound μ m g) :
    RecordBound μ m (f * g) := by
  obtain ⟨B, hb⟩ := hf.bound
  obtain ⟨C, hc⟩ := hg.bound
  refine ⟨hf.measurable.mul hg.measurable, B * C, ?_⟩
  filter_upwards [hb, hc] with x hx hy
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem indicator_one {s : Set α} (hs : MeasurableSet[m] s) :
    RecordBound μ m (s.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨(stronglyMeasurable_const.indicator hs).aestronglyMeasurable, 1, ?_⟩
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx]

theorem indicator (hf : RecordBound μ m f) {s : Set α} (hs : MeasurableSet[m] s) :
    RecordBound μ m (s.indicator f) := by
  have h := (indicator_one (μ := μ) hs).mul hf
  convert h using 1
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem integrable [IsFiniteMeasure μ] (hf : RecordBound μ m f) (hm : m ≤ m₀) :
    Integrable f μ := by
  obtain ⟨K, hk⟩ := hf.bound
  refine (integrable_const K).mono (hf.measurable.mono hm) ?_
  filter_upwards [hk] with x hx
  exact hx.trans (le_abs_self _)

theorem cond (hf : RecordBound μ m f) (n : MeasurableSpace α) :
    RecordBound μ n (μ[f | n]) := by
  obtain ⟨K, hk⟩ := hf.bound
  refine ⟨stronglyMeasurable_condExp.aestronglyMeasurable, |K|, ?_⟩
  have h : ∀ᵐ x ∂μ, |f| x ≤ |K| := hk.mono fun _ hx => hx.trans (le_abs_self _)
  exact (abs_condExp_ae_le_condExp_abs f).trans (condExp_le_nonneg_const (abs_nonneg K) h)

end RecordBound

theorem Reference.normalized [IsFiniteMeasure μ] (h : Reference μ V E R q) (hr : R ≤ m₀) :
    μ[q | E] =ᵐ[μ] fun _ => (1 : ℝ) := by
  have hh := h (fun _ => 1) aestronglyMeasurable_const
    ⟨1, Eventually.of_forall fun _ => (abs_one (α := ℝ)).le⟩
  simpa only [one_mul, condExp_const hr] using hh

end UniqueCFT.Entropy.Planar
end
