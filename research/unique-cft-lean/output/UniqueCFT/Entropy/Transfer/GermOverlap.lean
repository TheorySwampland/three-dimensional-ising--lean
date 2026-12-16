module

public import UniqueCFT.Entropy.Transfer.GermField

/-!
# A nontrivial germ from uniform overlap

If every neighborhood has a bounded L² vector pairing uniformly with one
fixed centered vector, the decreasing intersection is nontrivial. Neither
pointwise convergence nor convergence of the neighborhood vectors is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Submodule QFTModel.Ising3D
open scoped RealInnerProductSpace ENNReal

section Abstract

variable {Ω : Type*} {M : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem orthogonal_of_trivial
    (hm : M ≤ m₀) (Y : Lp ℝ 2 μ) (hY : ∫ ω, Y ω ∂μ = 0)
    (h : ∀ s : Set Ω, MeasurableSet[M] s → μ s ≠ 0 → μ sᶜ = 0) :
    Y ∈ (lpMeas ℝ ℝ M 2 μ)ᗮ := by
  have hz (s : Set Ω) (hs : MeasurableSet[M] s) : ∫ ω in s, Y ω ∂μ = 0 := by
    by_cases hn : μ s = 0
    · rw [Measure.restrict_eq_zero.mpr hn, integral_zero_measure]
    · have hi := (Lp.memLp Y).integrable (by norm_num)
      have he := integral_add_compl (hm _ hs) hi
      rwa [Measure.restrict_eq_zero.mpr (h s hs hn), integral_zero_measure, add_zero, hY] at he
  apply (Submodule.mem_orthogonal _ _).mpr
  intro X hX
  refine Lp.induction_stronglyMeasurable hm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun v => ⟪v, Y⟫ = 0) ?_ ?_ ?_ X (mem_lpMeas_iff_aestronglyMeasurable.mp hX)
  · intro c s hs hμ
    change ⟪indicatorConstLp 2 (hm s hs) hμ.ne c, Y⟫ = 0
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ, hz s hs, inner_zero_right]
  · intro g k hg hk _ _ _ hu hv
    rw [inner_add_left, hu, hv, add_zero]
  · exact isClosed_eq (continuous_subtypeVal.inner continuous_const) continuous_const

/-- Uniform overlap with a centered vector forces an event of intermediate
probability in the intersection of the decreasing sigma fields. -/
theorem exists_event_of_overlap {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ j, m j ≤ m₀) (ha : Antitone m)
    (Y : Lp ℝ 2 μ) (hY : ∫ ω, Y ω ∂μ = 0) {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    (h : ∀ j, ∃ X : Lp ℝ 2 μ, X ∈ lpMeas ℝ ℝ (m j) 2 μ ∧ ‖X‖ ≤ C ∧ d ≤ ⟪Y, X⟫) :
    ∃ A : Set Ω, MeasurableSet[⨅ j, m j] A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0 := by
  by_contra! hnull
  have ht : (⨅ j, m j) ≤ m₀ := (iInf_le _ 0).trans (hm 0)
  have hy := orthogonal_of_trivial ht Y hY hnull
  let P (j : ℕ) := lpMeas ℝ ℝ (m j) 2 μ
  let Q (j : ℕ) := (P j)ᗮ
  have hi : Monotone Q := fun _ _ hle =>
    orthogonal_le (Entropy.Kosaki.lpMeas_mono μ (ha hle))
  have hp (j : ℕ) : (P j).HasOrthogonalProjection := by
    let : Fact (m j ≤ m₀) := ⟨hm j⟩
    exact inferInstanceAs (lpMeas ℝ ℝ (m j) 2 μ).HasOrthogonalProjection
  have he : (⨆ j, Q j).topologicalClosure = (lpMeas ℝ ℝ (⨅ j, m j) 2 μ)ᗮ := by
    rw [← orthogonal_orthogonal_eq_closure, ← iInf_orthogonal,
      Entropy.Kosaki.lpMeas_iInf μ hm ha]
    simp only [Q, orthogonal_orthogonal, P]
  rw [← he] at hy
  obtain ⟨Z, hZ, hz⟩ := Metric.mem_closure_iff.mp
    (show Y ∈ closure ((⨆ j, Q j) : Submodule ℝ (Lp ℝ 2 μ)) from hy)
    (d / C) (div_pos hd hC)
  obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed Q hi.directed_le).mp hZ
  obtain ⟨X, hx, hX, hxY⟩ := h j
  have hzx := (Submodule.mem_orthogonal' (P j) Z).mp hj X hx
  have hbound := real_inner_le_norm (Y - Z) X
  rw [inner_sub_left, hzx, sub_zero] at hbound
  rw [dist_eq_norm, lt_div_iff₀ hC] at hz
  exact (not_le.mpr hz) (hxY.trans (hbound.trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))))

end Abstract

theorem localGerm_nontrivial_of_overlap {μ : FieldLaw} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (Y : Lp ℝ 2 μ.toMeasure)
    (hY : ∫ ω, Y ω ∂μ.toMeasure = 0) {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    (h : ∀ j, ∃ X : Lp ℝ 2 μ.toMeasure,
      X ∈ lpMeas ℝ ℝ (localField (germNeighborhood U j)) 2 μ.toMeasure ∧
      ‖X‖ ≤ C ∧ d ≤ ⟪Y, X⟫) :
    ∃ A : Set TemperedField, MeasurableSet[localGerm U] A ∧
      μ.toMeasure A ≠ 0 ∧ μ.toMeasure Aᶜ ≠ 0 := by
  rw [localGerm_eq hU]
  exact exists_event_of_overlap (m := fun j => localField (germNeighborhood U j))
    (fun _ => localField_le _) (fun _ _ hle => localField_mono
      (germNeighborhood_antitone _ hle)) Y hY hC hd h

end UniqueCFT.Coupling

end
