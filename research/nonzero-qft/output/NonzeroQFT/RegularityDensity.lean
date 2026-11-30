module

public import NonzeroQFT.RegularityMoment
public import NonzeroQFT.RegularityBump
public import NonzeroQFT.RegularityLebesgue
public import NonzeroQFT.RegularityOrder
public import NonzeroQFT.JointMeasureDensity
import NonzeroQFT.JointMeasureDensityUnique
import NonzeroQFT.OS
import NonzeroQFT.MomentWeighted
import NonzeroQFT.WickGrowth
import NonzeroQFT.CurrentStep
import NonzeroQFT.OSSymmetry
import NonzeroQFT.OSTensorPower

/-! The limit of mollified Ising moments as the radius decreases to zero. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom Set Metric
open scoped Topology NNReal

/-- A fixed profile translated to the insertion sites pairs its configuration-space
product with the representing joint measure. -/
theorem RepresentsJointMeasure.mollifiedMoment_eq_integral
    {μ : FieldLaw} {M : MomentDistribution} {n : ℕ} {ρ : Measure (Config 2 n)}
    (hρ : RepresentsJointMeasure M n ρ) (hM : RepresentsFieldMoments μ M)
    (x : Config 2 n) (r : ℝ) (hr : 0 < r) :
    mollifiedMoment μ x r hr = ∫ y, configBump x r hr y ∂ρ := by
  obtain ⟨T, hT⟩ := exists_realTensor n (fun i => unitBumpTest (x i) r hr)
  have heq : (T : Config 2 n → ℂ) = fun y => (configBump x r hr y : ℂ) := funext hT
  have hc : HasCompactSupport (T : Config 2 n → ℂ) := by
    rw [heq]
    exact (configBump_hasCompactSupport x r hr).comp_left Complex.ofReal_zero
  have hm := hM.apply_realTensor hT
  rw [(hρ.2 T hc).2, heq, integral_complex_ofReal] at hm
  simpa only [mollifiedMoment, ← unitBumpTest_eq_shiftProbe] using (Complex.ofReal_injective hm).symm

/-- The Radon–Nikodym derivative of the separated part of a locally finite
joint measure is locally integrable on the whole configuration space. -/
theorem locallyIntegrable_separatedJointDensity {n : ℕ} (ρ : Measure (Config 2 n))
    [IsLocallyFiniteMeasure ρ] : LocallyIntegrable (separatedJointDensity ρ) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact Measure.integrableOn_toReal_rnDeriv (hK.measure_lt_top (μ := ρ.restrict _)).ne

/-- Shrinking product smearings of the field law converge at almost every
configuration to the actual joint density. Any contribution supported on
coincidences is outside the support of all sufficiently narrow products. -/
theorem RepresentsJointMeasure.ae_tendsto_mollifiedMoment
    {μ : FieldLaw} {M : MomentDistribution} {n : ℕ} {ρ : Measure (Config 2 n)}
    (hρ : RepresentsJointMeasure M n ρ) (hM : RepresentsFieldMoments μ M)
    (hac : ρ.restrict {x | Function.Injective x} ≪ volume)
    {ι : Type*} {l : Filter ι} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) :
    ∀ᵐ x ∂volume, Tendsto (fun i => mollifiedMoment μ x (r i) (hr i)) l
      (𝓝 (separatedJointDensity ρ x)) := by
  let : ρ.Regular := hρ.1
  have h := NonzeroQFT.ae_tendsto_integral_ball_kernel (locallyIntegrable_separatedJointDensity ρ)
    (tendsto_nhdsWithin_iff.mpr ⟨hr₀, Eventually.of_forall hr⟩)
    (fun x i => configBump x (r i) (hr i)) ((8 : ℝ)^n)
    (fun x i => configBump_mass x (r i) (hr i)) (fun x i => configBump_support x (r i) (hr i))
    (fun x i y => by
      rw [abs_of_nonneg (configBump_nonneg x (r i) (hr i) y)]
      exact configBump_le x (r i) (hr i) y)
  filter_upwards [h, ae_injective_config n] with x hx hinj
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_setOf_injective_config 2 n).mem_nhds hinj)
  apply hx.congr'
  filter_upwards [hr₀.eventually_le_const hδ] with i hi
  have hs := (configBump_support x (r i) (hr i)).trans
    ((closedBall_subset_closedBall hi).trans hball)
  rw [hρ.mollifiedMoment_eq_integral hM,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ρ) (Function.support_subset_iff'.mp hs)]
  simpa only [separatedJointDensity, mul_comm] using
    (integral_toReal_rnDeriv_mul (f := configBump x (r i) (hr i)) hac)

/-- Positive real radii, ordered toward zero. -/
theorem tendsto_positiveRadius_atBot :
    Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ)) atBot (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_le_atBot (⟨ε / 2, half_pos hε⟩ : Ioi (0 : ℝ))] with r hr
  simpa only [Real.dist_eq, sub_zero, abs_of_pos r.2] using
    (show (r : ℝ) ≤ ε / 2 from hr).trans_lt (half_lt_self hε)

/-- A single representative for every chart, defined by the full positive-radius limit. -/
def mollifiedDensity (μ : FieldLaw) (n : ℕ) (x : Config 2 n) : ℝ :=
  limUnder atBot (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2)

/-- The positive-radius limit is a representative of the separated density. -/
theorem RepresentsJointMeasure.mollifiedDensity_ae_eq
    {μ : FieldLaw} {M : MomentDistribution} {n : ℕ} {ρ : Measure (Config 2 n)}
    (hρ : RepresentsJointMeasure M n ρ) (hM : RepresentsFieldMoments μ M)
    (hac : ρ.restrict {x | Function.Injective x} ≪ volume) :
    mollifiedDensity μ n =ᵐ[volume] separatedJointDensity ρ := by
  filter_upwards [hρ.ae_tendsto_mollifiedMoment hM hac _ (fun r => r.2)
    tendsto_positiveRadius_atBot] with x hx using hx.limUnder_eq

/-- The canonical mollified representative integrates to the actual joint measure
on separated configurations, including sets meeting arbitrarily small gaps. -/
theorem RepresentsJointMeasure.withDensity_mollifiedDensity
    {μ : FieldLaw} {M : MomentDistribution} {n : ℕ} {ρ : Measure (Config 2 n)}
    (hρ : RepresentsJointMeasure M n ρ) (hM : RepresentsFieldMoments μ M)
    (hac : ρ.restrict {x | Function.Injective x} ≪ volume) :
    (volume : Measure (Config 2 n)).withDensity (fun x => ENNReal.ofReal (mollifiedDensity μ n x)) =
      ρ.restrict {x | Function.Injective x} := by
  let : ρ.Regular := hρ.1
  let σ := ρ.restrict {x | Function.Injective x}
  have heq : (fun x => ENNReal.ofReal (mollifiedDensity μ n x)) =ᵐ[volume] σ.rnDeriv volume := by
    filter_upwards [hρ.mollifiedDensity_ae_eq hM hac, Measure.rnDeriv_ne_top σ volume] with x hx hσ
    rw [hx]
    exact ENNReal.ofReal_toReal hσ
  exact (withDensity_congr_ae heq).trans (Measure.withDensity_rnDeriv_eq _ _ hac)

/-- Any measurable kernel used in the angular argument represents the same
density almost everywhere when it pairs with the same joint distribution. -/
theorem RepresentsJointMeasure.mollifiedDensity_ae_eq_of_hasMeasurableSeparatedDensity
    {μ : FieldLaw} {M : MomentDistribution} {n : ℕ} {ρ : Measure (Config 2 n)}
    (hρ : RepresentsJointMeasure M n ρ) (hM : RepresentsFieldMoments μ M)
    (hac : ρ.restrict {x | Function.Injective x} ≪ volume)
    {K : CorrelationKernel} (hK : HasMeasurableSeparatedDensity M K) :
    mollifiedDensity μ n =ᵐ[volume] K n := by
  let : ρ.Regular := hρ.1
  apply (hρ.mollifiedDensity_ae_eq hM hac).trans
  apply ae_eq_of_represents_separatedMoments (M := M) _ (hK n).2.2.2
  intro f hf hdis
  obtain ⟨hi, heq⟩ := hρ.2 f hf
  obtain ⟨hint, hval⟩ := integral_separatedJointDensity hac f hi hdis
  exact ⟨hint, heq.trans hval⟩

/-- On every open chart with a common Lipschitz constant for the narrow
smearings, the actual joint density has this Lipschitz representative and
the smearings converge pointwise to it throughout the chart. -/
theorem RepresentsJointMeasure.mollifiedDensity_lipschitzOnWith
    {μ : FieldLaw} {M : MomentDistribution} {n : ℕ} {ρ : Measure (Config 2 n)}
    (hρ : RepresentsJointMeasure M n ρ) (hM : RepresentsFieldMoments μ M)
    (hac : ρ.restrict {x | Function.Injective x} ≪ volume)
    {U : Set (Config 2 n)} (hU : IsOpen U) {K : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hK : ∀ ε (hε : 0 < ε), ε ≤ R → LipschitzOnWith K (fun x => mollifiedMoment μ x ε hε) U) :
    LipschitzOnWith K (mollifiedDensity μ n) U ∧
      ∀ x ∈ U, Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot
        (𝓝 (mollifiedDensity μ n x)) :=
  NonzeroQFT.lipschitzOnWith_limUnder_of_ae_tendsto
    (hρ.ae_tendsto_mollifiedMoment hM hac _ (fun r => r.2) tendsto_positiveRadius_atBot) hU
    ((eventually_le_atBot (⟨R, hR⟩ : Ioi (0 : ℝ))).mono fun r hr => hK r r.2 hr)

/-- The open ordered locus has full volume. Assigning zero elsewhere gives a
Borel representative as soon as the mollified limit is continuous on this locus. -/
def orderedMollifiedDensity (μ : FieldLaw) (n : ℕ) : Config 2 n → ℝ :=
  {x : Config 2 n | DistinctAxisProjections x}.indicator (mollifiedDensity μ n)

theorem orderedMollifiedDensity_ae_eq (μ : FieldLaw) (n : ℕ) :
    orderedMollifiedDensity μ n =ᵐ[volume] mollifiedDensity μ n := by
  filter_upwards [ae_distinctAxisProjections n] with x hx
  exact Set.indicator_of_mem hx _

/-- Replacing any representing measurable kernel by the ordered mollified limit
preserves all separated test pairings and all local essential bounds. -/
theorem HasMeasurableSeparatedDensity.of_orderedMollifiedDensity
    {M : MomentDistribution} {K : CorrelationKernel} (hK : HasMeasurableSeparatedDensity M K)
    {μ : FieldLaw} (hlim : ∀ n, mollifiedDensity μ n =ᵐ[volume] K n)
    (hcont : ∀ n, ContinuousOn (mollifiedDensity μ n) {x | DistinctAxisProjections x}) :
    HasMeasurableSeparatedDensity M (orderedMollifiedDensity μ) := by
  classical
  intro n
  let U := {x : Config 2 n | DistinctAxisProjections x}
  have hU : IsOpen U := isOpen_distinctAxisProjections n
  obtain ⟨_, hnonneg, hbound, hrep⟩ := hK n
  have heq := (orderedMollifiedDensity_ae_eq μ n).trans (hlim n)
  have hmax : (fun x => max (mollifiedDensity μ n x) 0) =ᵐ[volume] mollifiedDensity μ n :=
    (hlim n).mono fun x hx => by simp only [hx, max_eq_left (hnonneg x)]
  have hpos := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hmax) hU
    ((hcont n).sup continuousOn_const) (hcont n)
  refine ⟨(hcont n).measurable_piecewise continuousOn_const hU.measurableSet, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [orderedMollifiedDensity, Set.indicator_of_mem hx]
      exact max_eq_left_iff.mp (hpos hx)
    · rw [orderedMollifiedDensity, Set.indicator_of_notMem hx]
  · intro R δ hδ
    obtain ⟨C, hC⟩ := hbound R δ hδ
    refine ⟨C, ?_⟩
    filter_upwards [hC, ae_restrict_of_ae heq] with x hx hx' using hx' ▸ hx
  · intro f hf hd
    obtain ⟨hi, hpair⟩ := hrep f hf hd
    have he : (fun x => (orderedMollifiedDensity μ n x : ℂ) * f x) =ᵐ[volume]
        fun x => (K n x : ℂ) * f x := heq.mono fun _ hx => by simp only [hx]
    exact ⟨hi.congr he.symm, hpair.trans (integral_congr_ae he.symm)⟩

private theorem IsProbeTangent.exists_separatedJointRepresentation_with_kernel
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ) :
    ∃ M : MomentDistribution, RepresentsFieldMoments μ M ∧
      (∀ n, ∃ ρ : Measure (Config 2 n), RepresentsJointMeasure M n ρ ∧
        ρ.restrict {x | Function.Injective x} ≪ volume) ∧
      ∃ K : CorrelationKernel, HasMeasurableSeparatedDensity M K := by
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l := hc
  refine ⟨M, hconv.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm, ?_,
    hconv.exists_measurableSeparatedDensity hle ht.1⟩
  intro n
  obtain ⟨ρ, hρ⟩ := hconv.exists_jointMeasure ht.1.1 n
  exact ⟨ρ, hρ, absolutelyContinuous_injective_of_separated_le ρ
    (hconv.measure_le_on_separated_region hle ht.1 hρ)⟩

/-- All arities of a reciprocal-mesh tangent share a representing distribution.
Their joint measures are absolutely continuous off coincidences. -/
theorem IsProbeTangent.exists_separatedJointRepresentation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ) :
    ∃ M : MomentDistribution, RepresentsFieldMoments μ M ∧
      ∀ n, ∃ ρ : Measure (Config 2 n), RepresentsJointMeasure M n ρ ∧
        ρ.restrict {x | Function.Injective x} ≪ volume := by
  obtain ⟨M, hM, hρ, _⟩ := ht.exists_separatedJointRepresentation_with_kernel
  exact ⟨M, hM, hρ⟩

/-- On reciprocal-mesh tangents the canonical ordered representative is a
measurable separated moment density once the native cuts give continuity
throughout the ordered locus. -/
theorem IsProbeTangent.exists_orderedMollifiedDensity
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hcont : ∀ n, ContinuousOn (mollifiedDensity μ n) {x | DistinctAxisProjections x}) :
    ∃ M : MomentDistribution, RepresentsFieldMoments μ M ∧
      HasMeasurableSeparatedDensity M (orderedMollifiedDensity μ) := by
  obtain ⟨M, hM, hρ, K, hK⟩ := ht.exists_separatedJointRepresentation_with_kernel
  refine ⟨M, hM, hK.of_orderedMollifiedDensity (fun n => ?_) hcont⟩
  obtain ⟨ρ, h, hac⟩ := hρ n
  exact h.mollifiedDensity_ae_eq_of_hasMeasurableSeparatedDensity hM hac hK

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
