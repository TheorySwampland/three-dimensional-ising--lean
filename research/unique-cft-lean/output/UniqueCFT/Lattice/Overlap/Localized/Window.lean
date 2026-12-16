module

public import UniqueCFT.Lattice.Overlap.Localized.Definition
public import UniqueCFT.Lattice.Overlap.Localized.Input

/-! Two-sided overlap control with no bound on the fields of distant
sites. The model retains all exterior observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Real QFTInfra.Foundation Observation Observation.Gibbs Gaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

section
variable {ν : CriticalState} {γ C c d δ u R : ℝ}
variable {D : Finset Site} {μ : Measure (Point 2)} {r : Point 2 → ↥D}
    {B : Type*} [NormedAddCommGroup B] {v : ↥D → B}

theorem LocalDose.joined_at (h : LocalDose ν γ C c d δ) (hc : 0 < c)
    (hu : 0 < u) (hsmall : u ≤ δ) (hs : 1 ≤ u * R)
    (hm : μ ≤ volume) (hr : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹)
    {i : ↥D} (hv : ‖v i‖ ^ 2 ≤ C / varianceScale ν R) :
    ‖v i‖ ^ 2 + ‖extendDirection (auxiliary ν R γ c u μ r) i‖ ^ 2 ≤
      d / varianceScale ν (u * R) := by
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  apply h u R hu hsmall hs _ _ hv
  by_cases hi : i ∈ activeSites μ r
  · rw [extendDirection, dite_eq_left hi]
    exact auxiliary_sq_le ν γ hR hc hu hm hr _
  · rw [extendDirection, dite_eq_right hi, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hv' := varianceScale_pos ν hR
    positivity

end

/-- The large-scale constants are selected before the two grids or
the observation subregion. The numerical moment order is two. -/
theorem DoseBound.local_windows {ν : CriticalState} {γ L : ℝ} (h : DoseBound ν γ)
    (C : ℝ) (hL : 0 ≤ L) :
    ∃ c K δ : ℝ, 0 < c ∧ 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ LocalWindows ν γ C L c K δ := by
  let ε := min 1 (gradientThreshold 2 / 4)
  have hε₀ : 0 < ε := lt_min one_pos (div_pos (gradientThreshold_pos (by norm_num)) (by norm_num))
  have hε : ε ≤ 1 := min_le_left _ _
  have hε' : 4 * ε ≤ gradientThreshold 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (min_le_right _ _)
  have hε₂ : ε ≤ gradientThreshold 2 := by linarith only [hε', hε₀]
  obtain ⟨d, hd, hth⟩ := exists_dose_threshold ν (by linarith : 0 < L + 2) hε₀
  obtain ⟨c, δ, hc, hδ, hδ', hloc⟩ := h.local C hd
  obtain ⟨A, hA, hArm⟩ := exists_arm_error ν
  let K := exp (π ^ 2 / 4 * (2 : ℝ) ^ 2 * A) * √2
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (by positivity)) (Real.one_le_sqrt.mpr (by norm_num))
  refine ⟨c, K, δ, hc, hK, hδ, hδ', ?_⟩
  intro B instB innerB measB borB dimB D I v a u R T μ instμ r
    hu hl hs ht hv ha hdose hvis hm mr hr hdiam
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  have hw := auxiliary_orthogonal ν R γ c u μ r
  have hi (i : ↥(activeSites μ r)) (k : ↥(visible v a i.val (u * R))) :=
    hloc.single hc hu hl ht ((SiteDose.active hdose i).input hs k)
  have hloc' (i : ↥(activeSites μ r)) (j : ↥(localBox i.val (u * R))) :=
    hloc.joined_at hc hu hl hs hm hr ((SiteDose.active hdose i).model hs j)
  have hvis' : InteractionRange v a (u * R) ((L + 2) * (u * T)) := by
    intro i j h k l hk hl
    exact (hvis i j h k l hk hl).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num)) (zero_le_one.trans ht))
  have hdata := moments_of_local_arrays hth (by linarith) hε
    (by norm_num : (1 : ℝ) ≤ 2) hε' hε₂ hA.le hArm hs ht hv ha hw hvis'
    (activeSites_diameter hR hs hr hdiam) hloc' hi
  exact Collision.Window.of_density (measurable_exteriorPrior v) (exteriorPrior_nonneg v)
    (exteriorPrior_sum v) hu (integrable_gridSignal ν R mr μ)
    (auxiliary_inner ν γ R hc hu mr) hdata.1

/-- Choose the same exponent for the overlap doses, the physical
covariance envelope, and all local windows of the two models. -/
theorem exists_local_windows (ν : CriticalState) (C : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ γ D c K δ : ℝ, 1 / 2 < γ ∧ γ < 3 / 4 ∧ 0 < D ∧ 0 < c ∧ 1 ≤ K ∧
      0 < δ ∧ δ ≤ 1 ∧ GridEnvelope ν γ D ∧ LocalWindows ν γ C L c K δ := by
  obtain ⟨_, γ, _, D, hα, hαγ, hγ, _, hD, _, hd, he⟩ := sliding_dose_envelope ν
  obtain ⟨c, K, δ, hc, hK, hδ, hδ', hw⟩ := hd.local_windows C hL
  exact ⟨γ, D, c, K, δ, hα.trans hαγ, hγ, hD, hc, hK, hδ, hδ', he, hw⟩

end UniqueCFT.Overlap
end

