module

public import UniqueCFT.Conformal.ObservationBoundProfile

/-! Bounded, compactly supported observation strengths. No smoothness
is required of the dose, which can jump at cell or layer boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- A bounded dose on a compact domain D. It may vanish on any
measurable subset of D. -/
structure CompactDose (D : Set (Point 2)) (dose : Point 2 → ℝ) : Prop where
  compact : IsCompact D
  measurable : Measurable dose
  bounded : ∃ C : ℝ, ∀ x, |dose x| ≤ C
  outside : ∀ x ∉ D, dose x = 0

variable {D : Set (Point 2)} {dose : Point 2 → ℝ} {h : ℝ}

theorem CompactDose.weighted (hd : CompactDose D dose) (Δ : ℝ)
    (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x) :
    MemLp (fun x => dose x * specialDenom (timeParameter h) x ^ (-Δ)) 2 volume := by
  let d := specialDenom (timeParameter h)
  let g (x : Point 2) := dose x * d x ^ (-Δ)
  have hcont : Continuous d := by
    unfold d specialDenom sqLength dotProduct
    fun_prop
  have hm : Measurable g := hd.measurable.mul (hcont.measurable.pow_const _)
  have hr : ContinuousOn (fun x => d x ^ (-Δ)) D := by
    intro x hx
    exact (hcont.continuousAt.rpow_const (Or.inl (hreg x hx).ne')).continuousWithinAt
  obtain ⟨B, hB⟩ := hd.compact.exists_bound_of_continuousOn hr
  obtain ⟨C, hC⟩ := hd.bounded
  have he : D.indicator g = g := by
    funext x
    by_cases hx : x ∈ D
    · exact Set.indicator_of_mem hx _
    · simp [hx, g, hd.outside x hx]
  change MemLp g 2 volume
  rw [← he, memLp_indicator_iff_restrict hd.compact.measurableSet.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hd.compact.measure_lt_top⟩
  apply MemLp.of_bound hm.aestronglyMeasurable (C * B)
  filter_upwards [ae_restrict_mem hd.compact.measurableSet] with x hx
  rw [show g x = dose x * d x ^ (-Δ) from rfl, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hC x) (hB x hx) (norm_nonneg _) ((abs_nonneg _).trans (hC x))

/-- All regular observations of a fixed compact domain sufficiently close
to time zero take their spin input in a common bounded window. -/
theorem eventually_regular_image (hD : IsCompact D) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ D,
      0 < specialDenom (timeParameter h) x ∧ ‖specialMap (timeParameter h) x‖ ≤ A := by
  obtain ⟨A, hA, hs⟩ := hD.isBounded.exists_pos_norm_lt
  refine ⟨A, hA, eventually_on_compact_fiber hD ?_⟩
  intro x hx
  have hp : 0 < specialDenom (timeParameter 0) x := by
    simp [timeParameter, specialDenom, sqLength]
  have hd : Continuous (fun z : ℝ × Point 2 => specialDenom (timeParameter z.1) z.2) := by
    unfold timeParameter specialDenom sqLength dotProduct
    fun_prop
  have hm : ContinuousAt (fun z : ℝ × Point 2 => specialMap (timeParameter z.1) z.2) (0, x) :=
    (contDiffAt_special_parameter (Pi.single 0 1) (z := (0, x)) hp).continuousAt
  have hl : ‖specialMap (timeParameter 0) x‖ < A := by
    simpa [timeParameter, specialMap, specialDenom, sqLength] using hs x hx
  exact ((hd.tendsto (0, x)).eventually_const_lt hp).and
    (hm.norm.tendsto.eventually_le_const hl)

end UniqueCFT.Observation.Spin
end
