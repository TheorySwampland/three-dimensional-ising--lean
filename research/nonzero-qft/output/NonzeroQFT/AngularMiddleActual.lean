module

public import NonzeroQFT.AngularMiddleWindow
public import NonzeroQFT.AngularMiddleProfile
public import NonzeroQFT.AngularClusterNormActual
public import NonzeroQFT.AngularPhysicalBoundsHeight
public import NonzeroQFT.AngularSortedStrip
public import NonzeroQFT.AngularHigher
import NonzeroQFT.CurrentStep
import NonzeroQFT.WickGrowth

/-! The two-middle-insertion induction for the physical Schwinger moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open InsertionOS NonzeroQFT OsterwalderSchraderAxiom Set Filter Complex

/-- The two middle insertions give the angular growth estimate at order `2k+4`
from plane invariance of the lower-order endpoints at order `2k+2`, using the
point-insertion cutoff of the same represented field law. -/
theorem IsProbeTangent.sortedAngularStripsAt_of_pointInsertionCutoff {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hp : ∀ j, 0 < N j) {M : MomentDistribution} (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcut : PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity)
    (k : ℕ)
    (hprev : SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2*(k+1))) :
    SortedAngularStripsAt (mollifiedDensity μ) (2*(k+2)) := by
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  intro i j hij x hx
  let OS := datum_of_tangent ν selectionProbe ht.1 hw hm (coordinateFieldMirror i)
  let S := angularOrderedSplit (k := k+1) i x
  obtain ⟨r₁,hr₁,F,hF,htrace⟩ := ht.exists_angularMiddleProfile (n := 2*(k+1)+1) hM hK hcut hij x hx
  obtain ⟨r₂,γ,hr₂,hγ,hmargin⟩ := exists_angularOrderedSplit_margin (k := k+1) hij hx
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hF' : DifferentiableOn ℂ F (angularVerticalStrip 0 r) :=
    hF.mono fun _ hz => (show _ < r from hz).trans_le (min_le_left _ _)
  have htrace' (α : ℝ) (hα : |α| < r) := htrace α (hα.trans_le (min_le_left r₁ r₂))
  have hmarg (α : ℝ) (hα : α ∈ Icc (-r) r) :=
    hmargin α (abs_le.mp ((abs_le.mpr hα).trans (min_le_right r₁ r₂)))
  obtain ⟨⟨L,R⟩⟩ := ht.exists_angularClusterOrbitPair_of_pointInsertionCutoff
    hM hK hcut OS hij S hr hγ (fun α hα => ⟨(hmarg α hα).2.1,(hmarg α hα).2.2.1⟩) hprev
  let w := r/2
  let t₀ := γ/2
  have hwr : w < r := half_lt_self hr
  have hinj : Function.Injective x := fun _ _ he => hx.injective (congrFun he i)
  obtain ⟨C,q,B₀,hC,_,_,H⟩ := exists_physicalAngular_height ν selectionProbe ht.1 hw hm i j
    hM hK ht.continuousOn_separatedMollifiedDensity hcut (k := k+1) x hinj hij hwr hγ
    (half_pos hγ) (show t₀ ≤ γ/2 from le_rfl) hmarg L R hF'
    (fun α hα => htrace' α (hα.trans_lt hwr))
  obtain ⟨C',hC',hbound⟩ := exists_angularMiddle_growth_window (w := w) (q := q)
    (c := Real.log 2 / 2) (M := B₀) (half_pos hr) hwr (half_pos hγ) hC.le hF'
    (fun u s a b freq hwin hs ha hb hfreq hf => by
      obtain ⟨B,hB,hBt,hval⟩ := H hwin hs ha hfreq hf hb
      exact ⟨B,zero_le_one.trans hB,hBt,hval⟩)
  have hsmall : w/2 ≤ r := (half_le_self (half_pos hr).le).trans hwr.le
  exact ⟨w/2,C',F,half_pos (half_pos hr),hC',
    hF'.mono (fun _ hz => (show _ < w/2 from hz).trans_le hsmall),
    fun _ ha => htrace' _ (ha.trans_le hsmall),hbound⟩

/-- The sliding infrared estimate supplies the point-insertion cutoff for the
sorted angular induction step. -/
theorem IsProbeTangent.sortedAngularStripsAt_of_lower {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hN : StrictMono N) (hp : ∀ j, 0 < N j) (hIR : SelectionSlidingInfrared ν) (k : ℕ)
    (hprev : SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2*(k+1))) :
    SortedAngularStripsAt (mollifiedDensity μ) (2*(k+2)) := by
  obtain ⟨_, hM, hK, hcut⟩ := ht.exists_pointInsertionCutoff hN hp hIR
  exact ht.sortedAngularStripsAt_of_pointInsertionCutoff hp hM hK hcut k hprev

/-- The higher angular estimate follows from the same sliding infrared estimate used
to construct the real spectral insertions. -/
theorem selectedHigherAngularEstimate_of_slidingInfrared (ν : CriticalState)
    (hIR : SelectionSlidingInfrared ν) : SelectedHigherAngularEstimate ν :=
  fun _ hN hp _ _ ht _ k hprev =>
    (ht.sortedAngularStripsAt_of_lower hN hp hIR k hprev).generic_mollified

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
