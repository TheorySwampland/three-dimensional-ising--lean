module

public import NonzeroQFT.InsertionOSKernel
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth nonnegative majorants for the compact endpoint probes in the insertion chain. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom Set

private theorem exists_envelope_on_compact (f : RealTest) {K U : Set (Point 2)}
    (hK : IsCompact K) (hU : IsOpen U) (hfK : tsupport (f : Point 2 → ℝ) ⊆ K) (hKU : K ⊆ U) :
    ∃ F : RealTest, HasCompactSupport (F : Point 2 → ℝ) ∧
      tsupport (F : Point 2 → ℝ) ⊆ U ∧ (∀ x, |f x| ≤ F x) ∧ ∀ x ∈ K, 1 ≤ F x := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨g, hg, hgunit, hgsupp, hgone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  let C := max 1 (SchwartzMap.seminorm ℝ 0 0 f)
  let G (x : Point 2) := C * g x
  have hG : tsupport G ⊆ closure V := by
    apply closure_mono
    intro x hx
    rw [← hgsupp]
    intro hzero
    exact hx (by simp [G, hzero])
  have hGc : HasCompactSupport G := hVc.of_isClosed_subset (isClosed_tsupport _) hG
  refine ⟨hGc.toSchwartzMap (contDiff_const.mul hg), hGc, hG.trans hVU, ?_, ?_⟩
  · intro x
    change |f x| ≤ C * g x
    by_cases hx : x ∈ tsupport (f : Point 2 → ℝ)
    · rw [(hgone x).mp (hfK hx), mul_one, ← Real.norm_eq_abs]
      exact (SchwartzMap.norm_le_seminorm ℝ f x).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (hgunit ⟨x, rfl⟩).1
  · intro x hx
    change 1 ≤ C * g x
    rw [(hgone x).mp hx, mul_one]
    exact le_max_left _ _

/-- A compact real test with topological support in an open set has a compact smooth
majorant there for its absolute value. -/
theorem exists_compact_envelope (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ))
    {U : Set (Point 2)} (hU : IsOpen U) (hfU : tsupport (f : Point 2 → ℝ) ⊆ U) :
    ∃ F : RealTest, HasCompactSupport (F : Point 2 → ℝ) ∧
      tsupport (F : Point 2 → ℝ) ⊆ U ∧ ∀ x, |f x| ≤ F x := by
  obtain ⟨F, hFc, hFU, hF, _⟩ := exists_envelope_on_compact f hf hU Subset.rfl hfU
  exact ⟨F, hFc, hFU, hF⟩

/-- A compact majorant in a nonempty open set can be chosen to have strictly positive mass. -/
theorem exists_compact_envelope_pos_mass (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ))
    {U : Set (Point 2)} (hU : IsOpen U) (hfU : tsupport (f : Point 2 → ℝ) ⊆ U)
    {x₀ : Point 2} (hx₀ : x₀ ∈ U) :
    ∃ F : RealTest, HasCompactSupport (F : Point 2 → ℝ) ∧
      tsupport (F : Point 2 → ℝ) ⊆ U ∧ (∀ x, |f x| ≤ F x) ∧ 0 < ∫ x : Point 2, F x := by
  obtain ⟨F, hFc, hFU, hF, hplateau⟩ := exists_envelope_on_compact f
    (hf.union (isCompact_singleton (x := x₀))) hU subset_union_left
    (union_subset hfU (singleton_subset_iff.mpr hx₀))
  have hpositive : 0 < F x₀ := zero_lt_one.trans_le (hplateau x₀ (Or.inr rfl))
  refine ⟨F, hFc, hFU, hF, (integral_pos_iff_support_of_nonneg
    (fun x => (abs_nonneg _).trans (hF x)) F.integrable).mpr ?_⟩
  apply Measure.measure_pos_of_mem_nhds volume
  exact (continuousAt_const.eventually_lt F.continuous.continuousAt hpositive).mono
    fun _ hz => ne_of_gt hz

/-- A positive-time probe has a nonnegative compact majorant supported strictly above
the level `-t / 8` and with positive mass for any positive step `t`. -/
theorem Probe.exists_endpoint_envelope_pos_mass {m : FieldMirror} (f : Probe m)
    {t : ℝ} (ht : 0 < t) :
    ∃ F : RealTest, HasCompactSupport (F : Point 2 → ℝ) ∧
      tsupport (F : Point 2 → ℝ) ⊆ {x | -t / 8 < m.level x} ∧
      (∀ x, |f.val x| ≤ F x) ∧ 0 < ∫ x : Point 2, F x := by
  have hside : tsupport (f.val : Point 2 → ℝ) ⊆ {x | 0 ≤ m.level x} := by
    apply closure_minimal _ (isClosed_le continuous_const m.continuous_level)
    intro x hx
    exact (lt_of_not_ge fun h => hx (f.property.2 x h)).le
  have hpoint : latticePoint 0 0 = (0 : Point 2) := by
    ext i
    simp [latticePoint]
  have hlevel : m.level 0 = 0 := by simpa only [hpoint, zero_mul] using m.level_grid 0 0
  have hcut : -t / 8 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ht) (by norm_num)
  apply exists_compact_envelope_pos_mass f.val f.property.1
    (isOpen_lt continuous_const m.continuous_level) (fun _ hx => hcut.trans_le (hside hx))
  exact hlevel ▸ hcut

/-- A positive-time probe has a nonnegative compact majorant supported strictly above
the level `-t / 8` for any positive step `t`. -/
theorem Probe.exists_endpoint_envelope {m : FieldMirror} (f : Probe m) {t : ℝ} (ht : 0 < t) :
    ∃ F : RealTest, HasCompactSupport (F : Point 2 → ℝ) ∧
      tsupport (F : Point 2 → ℝ) ⊆ {x | -t / 8 < m.level x} ∧ ∀ x, |f.val x| ≤ F x := by
  obtain ⟨F, hFc, hF, hdom, _⟩ := f.exists_endpoint_envelope_pos_mass ht
  exact ⟨F, hFc, hF, hdom⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

end
