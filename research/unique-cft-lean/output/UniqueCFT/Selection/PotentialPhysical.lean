module

public import UniqueCFT.Selection.PotentialLoop
public import UniqueCFT.Selection.PotentialTest
public import UniqueCFT.Selection.PotentialWeight
public import UniqueCFT.Selection.PotentialAngle

/-! Passage from a moving-scale table to a fixed physical angle window.
The measured space may combine log-time and the two radius labels.
At each late time, H is the raw fine-aperture average, K the coarse one,
and P the physical window reading. The time shifts ξ are relative to the
observation center. A bounded label density χ is used for the physical
test, while the table value uses the reference density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An observation of a raw reading against the exponential kernel and
the reference measure on radius labels. -/
structure KernelReading (α : ℝ) (μ : Measure Ω) (ξ H : Ω → ℝ) (m : ℝ) : Prop where
  time : Measurable ξ
  reading : Measurable H
  integrable : Integrable (fun z => timeKernel α (ξ z) * H z) μ
  value : (∫ z, timeKernel α (ξ z) * H z ∂μ) = m

/-- Compact time test of a physical reading with a bounded radius density. -/
def physicalTest (φ : ℝ → ℝ) (μ : Measure Ω) (ξ χ P : Ω → ℝ) : ℝ :=
  ∫ z, φ (ξ z) * (χ z * P z) ∂μ

variable {α A B C : ℝ} {φ : ℝ → ℝ}

section Single

variable {μ : Measure Ω} {ξ H K P χ : Ω → ℝ} {m n : ℝ}

/-- Integrability with the radius test inserted. -/
theorem KernelReading.weighted (h : KernelReading α μ ξ H m)
    (hχ : Measurable χ) (hb : ∀ᵐ z ∂μ, |χ z| ≤ B) :
    Integrable (fun z => timeKernel α (ξ z) * (χ z * H z)) μ := by
  refine (h.integrable.bdd_mul hχ.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb : ∀ᵐ z ∂μ, ‖χ z‖ ≤ B)).congr ?_
  exact Eventually.of_forall fun z => mul_left_comm _ _ _

/-- A pointwise angular comparison transfers to the compact physical test.
Only the absolute difference of the table readings is used. -/
theorem KernelReading.physical_bound (h : KernelReading α μ ξ H m)
    (h' : KernelReading α μ ξ K n)
    (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hφ : TimeTest φ) (hd : ∀ s, |φ s| ≤ C * timeKernel α s)
    (hχ : Measurable χ) (hb : ∀ᵐ z ∂μ, |χ z| ≤ B)
    (hP : Measurable P) (ha : ∀ᵐ z ∂μ, |P z - H z| ≤ A * (K z - H z)) :
    |physicalTest φ μ ξ χ P - physicalTest φ μ ξ χ H| ≤ C * B * A * |n - m| := by
  have hw : Measurable (fun z => φ (ξ z) * χ z) :=
    (hφ.smooth.continuous.measurable.comp h.time).mul hχ
  have hbw : ∀ᵐ z ∂μ, |φ (ξ z) * χ z| ≤ C * B * timeKernel α (ξ z) := by
    filter_upwards [hb] with z hz
    rw [abs_mul, mul_right_comm C B]
    exact mul_le_mul (hd _) hz (abs_nonneg _) (mul_nonneg hC (timeKernel_nonneg hα _))
  have he := weighted_gap (fun z => timeKernel_nonneg hα (ξ z)) hA (mul_nonneg hC hB)
    hw hbw h.reading hP h.integrable h'.integrable ha
  rw [h.value, h'.value] at he
  simpa only [physicalTest, mul_assoc] using he

end Single

variable {M : ℕ → ℝ → ℝ} {T L k : ℕ → ℕ} {D R t e r : ℕ → ℝ}
  {μ : ℕ → Measure Ω} [∀ j, SFinite (μ j)]
  {ξ χ H : ℕ → Ω → ℝ} {K P : ℕ × ℕ → Ω → ℝ}

/-- The physical test at fixed angle agrees with the moving table in
the iterated limit. No bound on the absolute moving value is assumed.
The pointwise comparison in the last hypothesis is supplied by
`AngleDensity.compare_window` for the standard angular law. -/
theorem ApertureControl.physical_test (h : ApertureControl M T L D R)
    (hM : PotentialControl M T L e) (hk : Tendsto k atTop atTop)
    (ht : QuietSequence M T L k t)
    (hφ : TimeTest φ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : Tendsto r atTop (𝓝 0))
    (hi : ∀ᶠ j in atTop, KernelReading α (μ j) (ξ j) (H j) (M (k j) (t j)) ∧
      Measurable (χ j) ∧ ∀ᵐ z ∂μ j, |χ j z| ≤ B)
    (ha : ∀ᶠ j in atTop, ∀ s ∈ Icc (-1 : ℝ) 1,
      |timeAverage α (μ j) (ξ j) (fun z => χ j z * H j z) s - M (k j) (t j + s)| ≤
      C * (deriv (M (k j)) (t j + s) + r j))
    (hj : ∀ᶠ ij in iteratedTail,
      KernelReading α (μ ij.2) (ξ ij.2) (K ij) (M ij.1 (t ij.2)) ∧ Measurable (P ij) ∧
      ∀ᵐ z ∂μ ij.2, |P ij z - H ij.2 z| ≤ A * (K ij z - H ij.2 z)) :
    Tendsto (fun ij => physicalTest φ (μ ij.2) (ξ ij.2) (χ ij.2) (P ij) -
      endpointSample M k t ij) iteratedTail (𝓝 0) := by
  have hraw : Tendsto (fun j => physicalTest φ (μ j) (ξ j) (χ j) (H j) - M (k j) (t j))
      atTop (𝓝 0) := by
    refine hM.raw_test_limit (H := fun j z => χ j z * H j z) hk ht hφ hα hC hr ?_ ha
    filter_upwards [hi] with j hji
    exact ⟨hji.1.time, hji.2.1.mul hji.1.reading, hji.1.weighted hji.2.1 hji.2.2⟩
  have hlim := hraw.abs
  rw [abs_zero] at hlim
  obtain ⟨W, hW, hd⟩ := hφ.dominated hα
  refine h.test_error hk ht (C := W * B * A) (tendsto_snd_iterated.mpr hlim) ?_
  have hlate : Tendsto (Prod.snd : ℕ × ℕ → ℕ) iteratedTail atTop :=
    tendsto_snd.mono_left curry_le_prod
  filter_upwards [hlate.eventually hi, hj] with ij h₁ h₂
  have he := h₁.1.physical_bound h₂.1 hα hA hB hW hφ hd h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
  exact (abs_sub_le _ (physicalTest φ (μ ij.2) (ξ ij.2) (χ ij.2) (H ij.2)) _).trans
    (add_le_add he le_rfl)

end UniqueCFT.Selection
end
