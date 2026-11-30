module

public import NonzeroQFT.InsertionChain
public import NonzeroQFT.InsertionRowBound
public import NonzeroQFT.WickGrowth
public import NonzeroQFT.CurrentStep
public import NonzeroQFT.OS
public import NonzeroQFT.HermiteCompactness

/-! Uniform logarithmic growth for smeared insertion chains of the selected law, (A35). -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom

/-- The constants have the order of quantification needed for spectral truncation.
The spacing factor grows at most cubically in inverse spacing. The endpoint factor
depends only on endpoint count and separation, uniformly in spacing, row length,
mollifier and centers. The chain and endpoints may have different profiles. -/
theorem ProbeMomentsConverge.exists_insertion_chain_bound {ν : CriticalState}
    {scale : ℕ → ℕ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val selectionProbe
      (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    ∃ (C : ℝ) (D : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < D k r) ∧
      ∀ t : ℝ, 0 < t → ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1 + t⁻¹ ^ 3) ∧
      ∀ (N k : ℕ) (r : ℝ), 0 < r → ∀ (f F : Fin (N+k) × Fin 2 → RealTest)
        (chain : Fin (2*N) ↪ Fin (N+k) × Fin 2) (origin v : Point 2) (ε : ℝ),
        ‖v‖ = 1 → ε ≤ t/8 →
        (∀ i, IsUnitBumpAt (F (chain i)) (insertionRowCenter origin v t i) ε) →
        (∀ i, HasCompactSupport (F i)) → (∀ i x, |f i x| ≤ F i x) →
        (∀ i, (∫ x, F i x) = 1) →
        (∀ i, i ∉ Set.range chain → ∀ j ≠ i, ∀ x y, F i x ≠ 0 → F j y ≠ 0 → r ≤ dist x y) →
        |∫ ω, ∏ i, ω (f i) ∂μ.toMeasure| ≤
          D k r * ((N : ℝ) + 1)^(2*k) * (B * Real.log (Real.exp 1 + N))^N := by
  have ha := isMesh_inverseScale hscale hp
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν scale hp
  obtain ⟨l, hl, hle, M, hM⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hl
  have hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale scale) M l := hM
  have hrep := hc.representsFieldMoments hle (Eventually.of_forall
    fun j => isMagnetizationAtMesh (ha.1 j)) hm
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 2
  obtain ⟨A, hA, hdom⟩ := hc.exists_twoPoint_measure_le hle ha hscale.tendsto_atTop hIR hρ
  let D (k : ℕ) (r : ℝ) := (2 * ((k : ℝ)+1) * max 1 (A * insertionCovarianceEnvelope r))^(2*k)
  refine ⟨1 + 36 * A, D, by positivity, ?_, ?_⟩
  · intro k r
    dsimp [D]
    exact pow_pos (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) _
  · intro t ht
    obtain ⟨B, hB, hBt, hrow⟩ := hρ.exists_insertionRow_covariance_bound hrep hA.le hdom ht
    refine ⟨B, hB, hBt, ?_⟩
    intro N k r hr f F chain origin v ε hv hε hfrow hcomp habs hmass hedge
    let L := A * insertionCovarianceEnvelope r
    have hL : 0 ≤ L := by dsimp [L, insertionCovarianceEnvelope]; positivity
    apply hm.abs_chain_moment_le ha.1 N k f F hcomp habs chain hB hL
      (hrow N origin v hv ε hε (fun i => F (chain i)) hfrow)
    intro i hi j hji
    exact (hρ.integral_mul_le_of_distance_domination hrep hA.le hdom (hcomp i) (hcomp j)
      (fun x => (abs_nonneg _).trans (habs i x)) (fun x => (abs_nonneg _).trans (habs j x))
      (hmass i) (hmass j) hr (hedge i hi j hji)).2

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
