module

public import UniqueCFT.Selection.PotentialLabel
import Mathlib.Tactic.Linarith

/-! End-to-end comparison for a radius-square observation. A bound
on the two partial derivatives along slices and a bound on their
integral supply the time testing error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The raw observation at a quiet center. On the unit window its
smoothed reading equals the table value and its two log-radius partial
derivatives have integral at most the time derivative. -/
structure LabelWindow (α a b r : ℝ) (ν : Measure Ω) (ξ : Ω → ℝ)
    (H : (ℝ × ℝ) × Ω → ℝ) (M : ℝ → ℝ) (t : ℝ) : Prop where
  time : Measurable ξ
  reading : Measurable H
  integrable : Integrable (fun z => timeKernel α (ξ z.2) * H z) (observationLaw a b ν)
  mean : ∀ s ∈ Icc (-1 : ℝ) 1,
    timeAverage α (observationLaw a b ν) (ξ ∘ Prod.snd) H s = M (t + s)
  slope : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ G J : ℝ × ℝ → ℝ,
    SquareSlope (labelAverage α ν ξ H s) G J a b r ∧
      (∫ z, G z + J z ∂labelSquare a b) ≤ deriv M (t + s)

variable {α a b A B : ℝ} {χ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}

section Single

variable {r t : ℝ} {M : ℝ → ℝ} {ν : Measure Ω} {ξ : Ω → ℝ} {H : (ℝ × ℝ) × Ω → ℝ}

/-- Return to the centered kernel form. -/
theorem LabelWindow.center (h : LabelWindow α a b r ν ξ H M t) :
    KernelReading α (observationLaw a b ν) (ξ ∘ Prod.snd) H (M t) := by
  refine ⟨h.time.comp measurable_snd, h.reading, h.integrable, ?_⟩
  simpa only [timeAverage, timeKernel, zero_sub, abs_neg, add_zero] using h.mean 0 (by norm_num)

/-- In a unit time window the radius error costs only the derivative
and four times the one-sided error. -/
theorem LabelWindow.deviation [SFinite ν] (h : LabelWindow α a b r ν ξ H M t)
    (hχ : LabelTest χ a b B) (hα : 0 < α) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |timeAverage α (observationLaw a b ν) (ξ ∘ Prod.snd) (fun z => χ z.1 * H z) s -
      M (t + s)| ≤ B * (b - a) * (deriv M (t + s) + 4 * r) := by
  obtain ⟨G, J, hg, hd⟩ := h.slope s hs
  rw [← h.mean _ hs]
  exact (hχ.deviation h.center hα (abs_le.mpr hs) hg).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hd _)
      (mul_nonneg hχ.nonneg (sub_nonneg.mpr hχ.width.le)))

end Single

variable {M : ℕ → ℝ → ℝ} {T L k : ℕ → ℕ} {D R t e r : ℕ → ℝ}
  {ν : ℕ → Measure Ω} [∀ j, SFinite (ν j)]
  {ξ : ℕ → Ω → ℝ} {H : ℕ → (ℝ × ℝ) × Ω → ℝ} {K P : ℕ × ℕ → (ℝ × ℝ) × Ω → ℝ}

/-- Recover a physical test at fixed aperture from square-slice bounds
and a pointwise comparison of angular readings. -/
theorem ApertureControl.measurement (h : ApertureControl M T L D R)
    (hM : PotentialControl M T L e) (hk : Tendsto k atTop atTop)
    (ht : QuietSequence M T L k t) (hφ : TimeTest φ) (hχ : LabelTest χ a b B)
    (hα : 0 < α) (hA : 0 ≤ A) (hr : Tendsto r atTop (𝓝 0))
    (hi : ∀ᶠ j in atTop, LabelWindow α a b (r j) (ν j) (ξ j) (H j) (M (k j)) (t j))
    (hj : ∀ᶠ ij in iteratedTail,
      KernelReading α (observationLaw a b (ν ij.2)) (ξ ij.2 ∘ Prod.snd) (K ij)
        (M ij.1 (t ij.2)) ∧ Measurable (P ij) ∧
      ∀ᵐ z ∂observationLaw a b (ν ij.2), |P ij z - H ij.2 z| ≤ A * (K ij z - H ij.2 z)) :
    Tendsto (fun ij => physicalTest φ (observationLaw a b (ν ij.2)) (ξ ij.2 ∘ Prod.snd)
      (χ ∘ Prod.fst) (P ij) - endpointSample M k t ij) iteratedTail (𝓝 0) := by
  have := labelSquare.probability hχ.width
  have : ∀ j, SFinite (observationLaw a b (ν j)) := by
    intro j
    unfold observationLaw
    infer_instance
  have hsmall : Tendsto (fun j => 4 * r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul 4
  refine h.physical_test (μ := fun j => observationLaw a b (ν j))
    (ξ := fun j => ξ j ∘ Prod.snd) (χ := fun _ => χ ∘ Prod.fst) (H := H)
    hM hk ht hφ hα hA hχ.nonneg (mul_nonneg hχ.nonneg (sub_nonneg.mpr hχ.width.le))
    hsmall ?_ ?_ hj
  · exact hi.mono fun j hwi =>
      ⟨hwi.center, hχ.measurable.comp measurable_fst, hχ.bound_prod (ν j)⟩
  · exact hi.mono fun _ hwi _ hs => hwi.deviation hχ hα hs

end UniqueCFT.Selection
end
