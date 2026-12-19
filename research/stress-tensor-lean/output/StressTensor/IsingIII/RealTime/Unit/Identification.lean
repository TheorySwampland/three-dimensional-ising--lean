module

public import StressTensor.IsingIII.RealTime.Unit.Generation
public import UniqueCFT.Conformal.Spectrum.CompletedGround
import UniqueCFT.Model.PlaneLocality
import UniqueCFT.Lattice.Planar.Reading

/-! Exact generation of the ordinary magnetic wedges. A compact plane
reading in an open region belongs to the additive completion there.
The two nets agree on each member of an open dual pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Unit.Model

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Planar UniqueCFT.Geometry UniqueCFT.Modular.Bisognano
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Metric

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {S V : Set Wedge.Point} {δ : ℝ}

private theorem at_zero (ho : IsOpen S) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ w ∈ closedBall z r, Diamond.nullFrame (planeLift w) ∈ S)
    {B : Space globalGerm (Probe.law μ p).toMeasure →L[ℂ]
      Space globalGerm (Probe.law μ p).toMeasure}
    (hb : B ∈ readings globalGerm (localGerm (closedBall z r)) (Probe.law μ p).toMeasure) :
    (Wick.identification hμ M.reconstruction).symm.conjStarAlgEquiv B ∈
      (completedGround hμ M.reconstruction).net.alg S := by
  let A := Pulse.plane ⁻¹' S
  have ha : IsOpen (Wick.planeSwap ⁻¹' A) :=
    (ho.preimage Pulse.continuous_plane).preimage Wick.continuous_planeSwap
  have hk : closedBall z r ⊆ Wick.planeSwap ⁻¹' A := by
    intro w hw
    change Pulse.plane (Wick.planeSwap w) ∈ S
    rw [← Wick.nullFrame_planeLift]
    exact hs w hw
  apply GNS.physicalPlane_le hμ M.reconstruction (GNS.plane_locality hμ M.reconstruction)
    (A := A) (Set.image_preimage_subset _ _)
  let D := canonical (ν := ν) hμ
  rw [GNS.physicalPlane, GNS.magneticPlane_eq hμ M.reconstruction D,
    Function.comp_apply, D.openNet_eq ha]
  obtain ⟨_,hf,hm,rfl⟩ := hb
  exact D.represent_reading_mem _ ha ⟨z,hk (mem_closedBall_self hr.le)⟩
    hk (isCompact_closedBall _ _) hf hm

theorem generated_le_completion (ho : IsOpen S) :
    M.generated hμ δ (Diamond.nullFrame ⁻¹' S) ≤
      represent M.J.symm ((completedGround hμ M.reconstruction).net.alg S) := by
  apply (M.generated_le hμ).mpr
  rintro _ ⟨s,z,r,hr,_,hs,B,hb,rfl⟩
  let d := Diamond.nullFrame (s • Diamond.time)
  let e := Homeomorph.addRight d
  have hx := M.at_zero hμ (ho.preimage e.continuous) hr (z := z) (fun w hw => by
    change Diamond.nullFrame (planeLift w) + Diamond.nullFrame (s • Diamond.time) ∈ S
    rw [← map_add]
    exact hs w hw) hb
  let U := GNS.translationUnitary M.S (s • Diamond.time)
  have hy : U.conjStarAlgEquiv ((Wick.identification hμ M.reconstruction).symm.conjStarAlgEquiv B)
      ∈ (completedGround hμ M.reconstruction).net.alg S := by
    have ht := Completion.translate M.S (completed_covariant hμ M.reconstruction) d (e ⁻¹' S)
    rw [show Diamond.nullFrame.symm d = s • Diamond.time from
      Diamond.nullFrame.symm_apply_apply _, Set.image_preimage_eq _ e.surjective] at ht
    rw [← ht]
    exact represent_mem U hx
  rw [← M.pull_planeOp]
  apply represent_mem M.J.symm
  unfold Edge.clock GNS.timeGroup
  dsimp only
  rw [neg_smul]
  exact hy

/-- Equality is asserted only where the original magnetic net is already
dual to an open spacelike partner. -/
theorem generated_eq_of_dual (hδ : 0 < δ) (ho : IsOpen S) (hv : IsOpen V)
    (hs : ∀ p ∈ S, ∀ q ∈ V, Wedge.spacelike p q)
    (hd : (magnetic R V).commutant = magnetic R S) :
    M.generated hμ δ (Diamond.nullFrame ⁻¹' S) = magnetic R S := by
  have hd' : (magnetic M.S V).commutant = magnetic M.S S := by
    unfold magnetic
    rw [← M.push_localAlg (Diamond.nullFrame ⁻¹' V), ← M.push_localAlg (Diamond.nullFrame ⁻¹' S),
      represent_commutant]
    exact congrArg (represent M.J) hd
  have he : (completedGround hμ M.reconstruction).net.alg S = magnetic M.S S :=
    Completion.eq_of_duality (ground hμ M.reconstruction).locality ho hv hs hd'
  refine le_antisymm ((M.generated_le_completion hμ ho).trans_eq ?_)
    (M.localAlg_le_generated hμ hδ (ho.preimage Diamond.nullFrame.continuous))
  rw [he]
  exact M.pull_localAlg _

theorem generated_right (hδ : 0 < δ) :
    M.generated hμ δ (Diamond.nullFrame ⁻¹' Wedge.region 0) = right R := by
  apply M.generated_eq_of_dual hμ hδ (Wedge.isOpen_region _) (Wedge.isOpen_opposite 0)
    (fun _ hp _ hq => Wedge.spacelike_opposite hp hq)
  change (left R).commutant = right R
  rw [← M.wedge_duality hμ, VonNeumannAlgebra.commutant_commutant]

theorem generated_left (hδ : 0 < δ) :
    M.generated hμ δ (Diamond.nullFrame ⁻¹' Wedge.opposite 0) = left R :=
  M.generated_eq_of_dual hμ hδ (Wedge.isOpen_opposite _) (Wedge.isOpen_region 0)
    (fun _ hp _ hq => Completion.spacelike_swap (Wedge.spacelike_opposite hq hp))
    (M.wedge_duality hμ)

end StressTensor.IsingIII.RealTime.Unit.Model
end
