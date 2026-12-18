module

public import StressTensor.Color.Expansion
import IsingI.OrderedTests

/-! The four colors each occur once, on pairwise disjoint nonnegative
smooth probes in the open chamber. The conclusion holds for every
subsequential magnetic field limit, without a conformal hypothesis. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Cone StressTensor.Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe_apply)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- Translation moves the whole closed support into the translated window. -/
theorem moved_mem {t : ℝ} {f : RealTest} {x : Point 2}
    (hx : x ∈ tsupport ⇑(moved t f)) : x - t • diagonal ∈ tsupport ⇑f := by
  have hs : tsupport ⇑(moved t f) ⊆ (fun y => y - t • diagonal) ⁻¹' tsupport ⇑f := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
    intro y hy
    exact subset_tsupport _ (show f (y - t • diagonal) ≠ 0 by
      rw [← shiftProbe_apply]; exact hy)
  exact hs hx

theorem moved_compact (t : ℝ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(moved t f) := by
  apply (hf.isCompact.image (continuous_id.add (continuous_const (y := t • diagonal)))).of_isClosed_subset
    (isClosed_tsupport _)
  intro x hx
  exact ⟨x - t • diagonal, moved_mem hx, sub_add_cancel _ _⟩

theorem moved_probe {f : RealTest} (hf : HasCompactSupport ⇑f) (hn : ∀ x, 0 ≤ f x) :
    ∀ᶠ t : ℝ in atTop, Probe (moved t f) := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  filter_upwards [eventually_gt_atTop r] with t ht
  refine ⟨moved_compact t hf, fun x => ?_, fun x hx => ?_⟩
  · rw [moved, shiftProbe_apply]
    exact hn _
  have hb := Metric.mem_closedBall.mp (hr (moved_mem hx))
  rw [dist_zero_right] at hb
  have h (i : Fin 3) : -r ≤ x i - t * diagonal i :=
    (abs_le.mp (show |x i - t * diagonal i| ≤ r by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x - t • diagonal) i).trans hb)).1
  have h0 := h 0
  have h1 := h 1
  norm_num [diagonal] at h0 h1
  constructor <;> linarith

/-- A strict four-color probe for the folded magnetic law. -/
theorem exists_positive (hμ : IsSubsequentialScalingLimit ν p a μ) :
    ∃ f : Fin 4 → RealTest, (∀ i, Probe (f i)) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
      0 < ∫ ω, word id f ω ∂μ.toMeasure := by
  obtain ⟨f, hf, hc, _, ho⟩ := IsingI.exists_ordered_tests
  have hp := eventually_all.mpr (fun i => moved_probe (hc i) (hf i).2)
  obtain ⟨t, ht, hw⟩ := (hp.and (word_eventually_pos hμ hf)).exists
  refine ⟨fun i => moved t (f i), ht, ?_, hw⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact lt_irrefl _ (ho i j h _ _ (moved_mem hi) (moved_mem hj))
  · exact lt_irrefl _ (ho j i h _ _ (moved_mem hj) (moved_mem hi))

end StressTensor.Color
end
