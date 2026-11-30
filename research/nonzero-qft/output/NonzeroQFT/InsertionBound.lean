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

/-- The field law has a joint covariance measure dominated off the diagonal by
the short- and long-distance powers used for the insertion row estimate. -/
def HasTwoPointEnvelope (μ : FieldLaw) : Prop :=
  ∃ (M : MomentDistribution) (ρ : Measure (Config 2 2)) (A : ℝ),
    RepresentsFieldMoments μ M ∧ RepresentsJointMeasure M 2 ρ ∧ 0 < A ∧
      ∀ r : ℝ, 0 < r → ρ.restrict {z | r < dist (z 0) (z 1)} ≤
        ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
          (volume : Measure (Config 2 2)).restrict {z | r < dist (z 0) (z 1)}

/-- The constants have the order of quantification needed for spectral truncation.
The spacing factor grows at most cubically in inverse spacing. The endpoint factor
depends only on endpoint count and separation, uniformly in spacing, row length,
mollifier and centers. The chain and endpoints may have different profiles. -/
abbrev InsertionChainBound (μ : FieldLaw) : Prop :=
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
        D k r * ((N : ℝ) + 1)^(2*k) * (B * Real.log (Real.exp 1 + N))^N

/-- Positive-mesh moment convergence supplies the Wick bound. The two-point
envelope supplies the chain rows and the edges incident to endpoints. -/
theorem ProbeMomentsConverge.exists_insertion_chain_bound_of_envelope {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν.val p a μ) (ha : ∀ j, 0 < a j)
    (henv : HasTwoPointEnvelope μ) : InsertionChainBound μ := by
  obtain ⟨M, ρ, A, hrep, hρ, hA, hdom⟩ := henv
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
    apply hm.abs_chain_moment_le ha N k f F hcomp habs chain hB hL
      (hrow N origin v hv ε hε (fun i => F (chain i)) hfrow)
    intro i hi j hji
    exact (hρ.integral_mul_le_of_distance_domination hrep hA.le hdom (hcomp i) (hcomp j)
      (fun x => (abs_nonneg _).trans (habs i x)) (fun x => (abs_nonneg _).trans (habs j x))
      (hmass i) (hmass j) hr (hedge i hi j hji)).2

/-- A chosen reciprocal-mesh joint limit transfers the selected pointwise decay
to the field law it represents. -/
theorem CutoffJointConvergenceAlong.hasTwoPointEnvelope_of_pointwiseDecay {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot] {μ : FieldLaw}
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hdecay : SelectedPointwiseDecay ν N) (hrep : RepresentsFieldMoments μ M) :
    HasTwoPointEnvelope μ := by
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 2
  obtain ⟨A, hA, hdom⟩ := hc.exists_twoPoint_measure_le_of_pointwiseDecay hle ha hN hdecay hρ
  exact ⟨M, ρ, A, hrep, hρ, hA, hdom⟩

/-- A chosen reciprocal-mesh joint limit transfers the infrared covariance
estimate to the field law it represents. -/
theorem CutoffJointConvergenceAlong.hasTwoPointEnvelope_of_slidingInfrared {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot] {μ : FieldLaw}
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hIR : SelectionSlidingInfrared ν) (hrep : RepresentsFieldMoments μ M) :
    HasTwoPointEnvelope μ :=
  hc.hasTwoPointEnvelope_of_pointwiseDecay hle ha hN
    (hIR.selectedPointwiseDecay ν.boxAverageBound hN) hrep

/-- Sliding-scale infrared control supplies the two-point envelope for the
probe-normalized tangent. -/
theorem ProbeMomentsConverge.hasTwoPointEnvelope_of_slidingInfrared {ν : CriticalState}
    {scale : ℕ → ℕ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val selectionProbe
      (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    HasTwoPointEnvelope μ := by
  have ha := isMesh_inverseScale hscale hp
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν scale hp
  obtain ⟨l, hl, hle, M, hM⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hl
  have hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale scale) M l := hM
  have hrep := hc.representsFieldMoments hle (Eventually.of_forall
    fun j => isMagnetizationAtMesh (ha.1 j)) hm
  exact hc.hasTwoPointEnvelope_of_slidingInfrared hle ha hscale.tendsto_atTop hIR hrep

/-- The chain estimate for the probe-normalized tangent under the original
sliding-scale infrared hypothesis. -/
theorem ProbeMomentsConverge.exists_insertion_chain_bound {ν : CriticalState}
    {scale : ℕ → ℕ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val selectionProbe
      (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    InsertionChainBound μ :=
  hm.exists_insertion_chain_bound_of_envelope (isMesh_inverseScale hscale hp).1
    (hm.hasTwoPointEnvelope_of_slidingInfrared hscale hp hIR)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
