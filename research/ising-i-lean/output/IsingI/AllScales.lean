module

public import IsingI.BubbleDefinition
public import IsingI.Negative
import IsingI.UniversalOS
import IsingI.Contact
import IsingI.PositivePair
import NonGaussianQFT.Sliding.Actual
import NonzeroQFT.BalancedRotation

/-! Strict fourth cumulants for a prescribed selection-probe limit.
A uniform bubble estimate transfers to the original law on every diverging
sequence of radii. No choice of a new field law is needed. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter MeasureTheory

variable {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}

/-- A single bubble constant on the sequence gives a strictly positive
deficit at the probe. The bound survives the given moment limit. -/
private theorem selection_deficit (hb : BubbleScales ν N)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    mixedMoment μ (fun _ : Fin 4 => selectionProbe.test) <
      3 * mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hb.bound
  obtain ⟨d, hd, hdef⟩ := ν.hasFourthCumulantBound.exists_probe_deficit hC
  have h₂ := (hm 2 (fun _ => selectionProbe.test)).2.2
  have h₄ := (hm 4 (fun _ => selectionProbe.test)).2.2
  have hle := le_of_tendsto_of_tendsto h₄ (((h₂.pow 2).const_mul 3).sub_const d)
    (Eventually.of_forall fun j => hdef (N j) (hb.two_le j) (hbound j))
  exact hle.trans_lt (sub_lt_self _ hd)

/-- The prescribed selection-probe tangent has a separated fourth-moment
witness. The joint distributions on a refining filter represent the same
law, and the contact estimate applies to arbitrary increasing radii. -/
theorem positiveFourth_of_bubbleScales (hb : BubbleScales ν N)
    (hN : StrictMono N) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    PositiveFourthLimit ν selectionProbe N μ := by
  have hp (j) : 0 < N j := (by decide : 0 < 2).trans_le (hb.two_le j)
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hcenter := centered_of_selection ht hm
  have hpair := ht.hasPositiveReflectedPairing hN hp hm
  obtain ⟨z, hz⟩ := ht.exists_isFieldLimit hm
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hpair
  have hos := ht.hasOSMoments_of_infrared_and_rotation hN.tendsto_atTop hw hm
    ν.selectionSlidingInfrared (properRotation_of_selection hN hp ht hm)
  have hqft : IsQFTTangent ν μ :=
    ⟨⟨inverseScale N, z, ht.1, hz⟩, hcenter, hos, hpair⟩
  have hδ := selection_deficit hb hm
  have hfour : FourthTangent ν N μ := by
    refine ⟨hN, ht, hm, hqft, hδ, ?_⟩
    obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
    let : l.NeBot := hl
    have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
    have hrep := hconv.representsFieldMoments hle
      (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
    obtain ⟨g, hg, hd, hne⟩ := hconv.exists_separated_fourth_ne_wick hle ht hrep
      (noDiagonalMass_of_selection hN hp hle hconv) selectionProbe_compact hδ.ne
    refine ⟨g, hg, hd, ?_⟩
    rw [connectedMoment_four μ hcenter]
    exact fun he => hne (by linarith only [he])
  refine ⟨hN, ht, hm, ?_, hqft, hb.strictFourth hfour, hfour.negativeSeparatedFourth⟩
  refine ⟨fun f => ⟨?_, hcenter f⟩, ?_, ht.selectionProbe_secondMoment hm⟩
  · simpa only [Fin.prod_const, pow_one] using (hm 1 (fun _ => f)).1
  · simpa only [Fin.prod_const] using (hm 2 (fun _ => selectionProbe.test)).1

/-- Discard a finite prefix to obtain bubble scales. The properties of the limiting
law transfer back to the original mesh, including its initial terms. -/
theorem positiveFourth_of_selection (hb : UniformBubble ν) (hp : ∀ j, 0 < N j)
    (hN : StrictMono N) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    PositiveFourthLimit ν selectionProbe N μ := by
  obtain ⟨k, hb'⟩ := hb.tail hN.tendsto_atTop
  let R := fun j => N (j + k)
  have hr : StrictMono R := hN.comp (strictMono_id.add_const k)
  have ht' : IsProbeTangent ν selectionProbe (inverseScale R) μ :=
    ⟨isMesh_inverseScale hr (fun j => hp (j + k)), ht.2.comp (tendsto_add_atTop_nat k)⟩
  have hm' : ProbeMomentsConverge ν selectionProbe (inverseScale R) μ :=
    fun n f => ⟨(hm n f).1, fun j => (hm n f).2.1 (j + k),
      (hm n f).2.2.comp (tendsto_add_atTop_nat k)⟩
  have h := positiveFourth_of_bubbleScales hb' hr ht' hm'
  exact ⟨hN, ht, hm, h.normalized, h.qft, h.strictFourth, h.separated⟩

/-- Both conclusions concern the given law. The selection probe itself
witnesses failure of every Gaussian law. -/
theorem negative_of_selection (hb : UniformBubble ν) (hp : ∀ j, 0 < N j)
    (hN : StrictMono N) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    QFTModel.Ising3D.QuantumFieldTheory.HasNegativeFourthCumulants μ ∧
      QFTModel.Ising3D.QuantumFieldTheory.HasNonGaussianMarginal μ := by
  have h := positiveFourth_of_selection hb hp hN ht hm
  exact ⟨negative_of_positive_fourth h, selectionProbe.test,
    h.not_gaussian selectionProbe.test selectionProbe.nonnegative selectionProbe.nonzero⟩

end IsingI
end
