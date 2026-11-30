module

public import NonzeroQFT.InsertionPointOperator
public import NonzeroQFT.RegularitySeparated
public import NonzeroQFT.InsertionDenseOperator

/-! The real point-insertion cutoff constructed from the canonical density of
the selected critical Ising law. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set MeasureTheory OsterwalderSchraderAxiom

/-- The canonical mollified density on the entire separated configuration locus,
with value zero assigned on collisions. -/
def separatedMollifiedDensity (μ : FieldLaw) (n : ℕ) : Config 2 n → ℝ :=
  {x : Config 2 n | Function.Injective x}.indicator (mollifiedDensity μ n)

@[simp] theorem separatedMollifiedDensity_of_injective {μ : FieldLaw} {n : ℕ} {x : Config 2 n}
    (hx : Function.Injective x) : separatedMollifiedDensity μ n x = mollifiedDensity μ n x :=
  indicator_of_mem hx _

theorem IsProbeTangent.continuousOn_separatedMollifiedDensity {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (n : ℕ) :
    ContinuousOn (separatedMollifiedDensity μ n) {x | Function.Injective x} :=
  (ht.continuousOn_mollifiedDensity_of_injective n).congr fun _ hx => separatedMollifiedDensity_of_injective hx

/-- The full separated representative, including nonordered projections, is a
Borel kernel for the same joint moment distribution. -/
theorem CutoffJointConvergenceAlong.hasMeasurableSeparatedDensity_separatedMollifiedDensity
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw} {M : MomentDistribution} {l : Filter ℕ}
    [l.NeBot] (hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l)
    (hle : l ≤ atTop) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) :
    HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ) := by
  classical
  intro n
  let U := {x : Config 2 n | Function.Injective x}
  have hU : IsOpen U := isOpen_setOf_injective_config 2 n
  have hcont := ht.continuousOn_mollifiedDensity_of_injective n
  obtain ⟨_,hpos,hbound,hrep⟩ := hc.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht n
  have he := orderedMollifiedDensity_ae_eq μ n
  have hse : separatedMollifiedDensity μ n =ᵐ[volume] mollifiedDensity μ n :=
    (ae_injective_config n).mono (fun x hx => separatedMollifiedDensity_of_injective hx)
  have heq := hse.trans he.symm
  have hmax := he.symm.mono (fun x hx => max_eq_left (le_trans (hpos x) hx.symm.le))
  have hlocal := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hmax) hU
    (hcont.sup continuousOn_const) hcont
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold separatedMollifiedDensity
    convert hcont.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hU.measurableSet using 1
    ext x
    by_cases h : Function.Injective x <;> simp [h]
  · intro x
    by_cases hx : x ∈ U
    · rw [separatedMollifiedDensity_of_injective hx]
      exact max_eq_left_iff.mp (hlocal hx)
    · exact le_of_eq (indicator_of_notMem hx _).symm
  · intro R δ hδ
    obtain ⟨C,hC⟩ := hbound R δ hδ
    refine ⟨C,?_⟩
    filter_upwards [hC, ae_restrict_of_ae heq] with x hx hx' using hx' ▸ hx
  · intro f hf hd
    obtain ⟨hI,hF⟩ := hrep f hf hd
    have hfun : (fun x => (separatedMollifiedDensity μ n x : ℂ) * f x) =ᵐ[volume]
        (fun x => (orderedMollifiedDensity μ n x : ℂ) * f x) := heq.mono fun x hx => by simp only [hx]
    exact ⟨hI.congr hfun.symm, hF.trans (integral_congr_ae hfun.symm)⟩

/-- The actual selected critical Ising law has the real point insertion and its
uniform spectral cutoff, using a covariance envelope of this law and its canonical density in every arity. -/
theorem IsProbeTangent.exists_pointInsertionCutoff_of_envelope {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hp : ∀ j, 0 < N j)
    (henv : HasTwoPointEnvelope μ) :
    ∃ (M : MomentDistribution) (hM : RepresentsFieldMoments μ M)
      (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ)),
      InsertionOS.PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity := by
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have h : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hM := h.representsFieldMoments hle (Eventually.of_forall
    fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
  have hK := h.hasMeasurableSeparatedDensity_separatedMollifiedDensity hle ht
  exact ⟨M,hM,hK,InsertionOS.exists_pointInsertion_cutoff_of_envelope hm ht.1.1 henv hM hK _⟩

/-- The actual selected critical Ising law has the real point insertion and its
uniform spectral cutoff, using its canonical separated density in every arity. -/
theorem IsProbeTangent.exists_pointInsertionCutoff {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hN : StrictMono N)
    (hp : ∀ j, 0 < N j) (hIR : SelectionSlidingInfrared ν) :
    ∃ (M : MomentDistribution) (hM : RepresentsFieldMoments μ M)
      (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ)),
      InsertionOS.PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity := by
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  exact ht.exists_pointInsertionCutoff_of_envelope hp
    (hm.hasTwoPointEnvelope_of_slidingInfrared hN hp hIR)

/-- On the selected susceptibility records, the coincidence-free field measures
supply uniqueness on the entire OS Hilbert space. -/
theorem SusceptibilityRecords.pointInsertion_eq {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (hrec : SusceptibilityRecords ν N) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hN : StrictMono N) (hp : ∀ j, 0 < N j) (hIR : SelectionSlidingInfrared ν)
    {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l) (hle : l ≤ atTop)
    {hM : RepresentsFieldMoments μ M} {i : Fin 3} {OS : InsertionOS.Datum μ (coordinateFieldMirror i)}
    {t : ℝ} {htime : 0 < t}
    (A A' : InsertionOS.PointInsertion OS hM
      (hconv.hasMeasurableSeparatedDensity_separatedMollifiedDensity hle ht)
      ht.continuousOn_separatedMollifiedDensity htime) : A = A' := by
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  apply InsertionOS.PointInsertion.eq_of_selected
    (ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)) hN hp hIR _ A A'
  intro n
  obtain ⟨ρ, hρ, hzero, _⟩ := hrec.exists_jointMeasure_withDensity hN hp hle hconv n
  exact ⟨ρ, hρ, hzero⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
