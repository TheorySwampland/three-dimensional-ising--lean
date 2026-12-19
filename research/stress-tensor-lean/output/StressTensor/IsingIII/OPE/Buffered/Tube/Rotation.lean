module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary
public import UniqueCFT.Conformal.Tube.Ordered
public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceWord
public import UniqueCFT.Field.Spectrum.ShiftPairing

/-! Identify the magnetic spectrum and ordered Euclidean smearing
in the original GNS space, including the degree-zero source. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open UniqueCFT UniqueCFT.GNS.Spectrum QFTModel.Ising3D

variable {R : WightmanFamily 2} {E : Wick.Euclidean 2}

/-- Packets are continuous in the Schwartz topology strictly inside the tube. -/
theorem packet_continuousAt {z : Position n} (hz : z ∈ forwardTube 2 n) :
    ContinuousAt packet z := by
  have hc : ContinuousOn (@packet n) (forwardTube 2 n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_multiDimPsiZExt_comp_of_mem_tube _ (forwardConeFlat_isOpen 2 n)
      (forwardConeFlat_convex 2 n) (cone n) (rToEForwardConeFlat_salient n)
      (fun w : forwardTube 2 n => flattenCLEquiv n (2+1) w.val)
      ((flattenCLEquiv n (2+1)).continuous.comp continuous_subtypeVal)
      (fun w => flatten_mem w.property)
  exact hc.continuousAt ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hz)

theorem source_mem (f : Wick.Source 2 n) {x : Config 2 n} (hx : x ∈ tsupport (⇑f.f)) :
    wickRotate x ∈ forwardTube 2 n :=
  IsingI.wickRotate_mem_forwardTube (f.ordered hx)

/-- The original representative chosen by OS reconstruction and the
integrated tube packet agree at every momentum in the dual cone. -/
theorem source_frequency {f : Wick.Source 2 n} {φ : Test 2 n} (hφ : Wick.Matches f φ)
    {p : Momentum n} (hp : p ∈ DualConeFlat (ForwardConeFlat 2 n)) :
    physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) φ) p =
      ∫ x : Config 2 n, packet (wickRotate x) p * f.f x := by
  let q := section43CumulativeTailMomentumCLE 2 n p
  have hq : q ∈ section43PositiveEnergyRegion 2 n :=
    section43CumulativeTailMomentumCLE_mem_positiveEnergy_of_mem_dualCone 2 n hp
  have he := hφ.representative q hq
  rw [section43FourierLaplaceIntegral_eq_wickRotatePhaseIntegral_of_mem_positiveEnergy
    2 n _ _ hq, section43FrequencyRepresentative, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply] at he
  simp only [q, ContinuousLinearEquiv.symm_apply_apply] at he
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f.f x = 0
  · simp [hx]
  rw [packet_apply (source_mem f (subset_tsupport _ hx)) hp]
  have hw : (fun k => wickRotatePoint (x k)) = wickRotate x := by
    funext k j
    by_cases hj : j = 0 <;> simp [wickRotatePoint, wickRotate, hj]
  rw [hw]

/-- Matching original real magnetic words identifies the entire
vector distribution of the magnetic label. -/
theorem original_distribution {Label : Type*} {J : JointField 2 (GNS.space R) Label}
    {W : JointDistribution 2 Label} (hJ : J.IsRegular) (hW : J.Represents W) {σ : Label}
    (hσ : ∀ v : List RealTest, J.vector (v.map fun f => (σ, JointField.complexify f)) =
      GNS.vector R v) (P : Wick.Pair E R) (n : ℕ) :
    distribution hJ hW (fun _ : Fin n => σ) = P.joint n := by
  let l := fun _ : Fin n => σ
  refine (existsUnique_joint (fun f => J.wordVector l (fun i => JointField.complexify (f i)))
    (W (n+n) (pairLabels J l l)) (real_word_gram hJ hW l l)).unique
      (distribution_real hJ hW l) ?_
  intro f F hF
  rw [P.joint_ofFn f F hF, ← hσ, List.map_ofFn]
  rfl

#check @packet_continuousAt
#print axioms packet_continuousAt
#check @source_frequency
#print axioms source_frequency
#check @original_distribution
#print axioms original_distribution

end StressTensor.IsingIII.OPE.Buffered.Tube
end
