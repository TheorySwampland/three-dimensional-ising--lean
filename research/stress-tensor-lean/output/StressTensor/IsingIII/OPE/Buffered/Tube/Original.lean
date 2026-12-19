module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Rotation
public import StressTensor.IsingIII.OPE.Buffered.Tube.Exchange
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Smear
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit

/-! On the Wick slice the vector distribution reconstructs the
original positive-time magnetic ket. The argument applies directly
to compact ordered sources and then to arbitrary narrowing words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open UniqueCFT UniqueCFT.GNS.Spectrum QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {R : WightmanFamily 2} {E : Wick.Euclidean 2}

theorem wick_continuousAt (V : Test 2 n →L[ℂ] H) {x : Config 2 n}
    (hx : wickRotate x ∈ forwardTube 2 n) :
    ContinuousAt (fun y => point V (wickRotate y)) x :=
  V.continuous.continuousAt.comp ((test n).continuous.continuousAt.comp
    ((packet_continuousAt hx).comp (UniqueCFT.Tube.wickLinear n).continuous.continuousAt))

theorem source_integrable (P : Wick.Pair E R) (f : Wick.Source 2 n) :
    Integrable (fun x => f.f x • point (P.joint n) (wickRotate x)) := by
  have hc : Continuous (fun x => f.f x • point (P.joint n) (wickRotate x)) := by
    refine continuous_of_tsupport fun x hx => ?_
    exact f.f.continuous.continuousAt.smul (wick_continuousAt _
      (source_mem f (tsupport_smul_subset_left _ _ hx)))
  exact hc.integrable_of_hasCompactSupport (f.compact.smul_right (f' := _))

/-- Smeared Euclidean tube vectors are the compact ordered source
vectors in the prescribed physical representation. -/
theorem source_point (P : Wick.Pair E R) (f : Wick.Source 2 n) :
    P.ket f = ∫ x, f.f x • point (P.joint n) (wickRotate x) := by
  obtain ⟨φ,hφ⟩ := Wick.matches_exists f
  apply ext_inner_left ℂ
  intro u
  let T := P.jointFrequency n u
  let g := fun x : Config 2 n => packet (wickRotate x)
  have hg (x) (hx : x ∈ tsupport (⇑f.f)) : ContinuousAt g x :=
    (packet_continuousAt (source_mem f hx)).comp (UniqueCFT.Tube.wickLinear n).continuous.continuousAt
  obtain ⟨ψ,hψ,ht⟩ := compact_exchange T f.f f.compact g hg
  have he := hasFourierSupportIn_eqOn (P.jointFrequency_support n u)
    (φ := physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) φ))
    (ψ := ψ) (fun p hp => (source_frequency hφ hp).trans (hψ p).symm)
  have hi : _root_.unflattenSchwartzNPoint (d := 2)
      (OSReconstruction.flattenSchwartzNPoint (d := 2) φ) = φ := by
    apply SchwartzMap.ext
    intro x
    change φ ((flattenCLEquivReal n (2+1)).symm ((flattenCLEquivReal n (2+1)) x)) = φ x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [P.jointFrequency_apply, hi, P.joint_eq_ket hφ] at he
  refine he.trans (ht.trans (Eq.trans ?_
    ((innerSL ℂ u).integral_comp_comm (source_integrable P f))))
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

theorem ordered_point (P : Wick.Pair E R) (u : OrderedTest n) :
    P.word u = ∫ x, wardProduct u.f x • point (P.joint n) (wickRotate x) := by
  rw [Wick.Pair.word, source_point]
  apply integral_congr_ae
  filter_upwards with x
  rw [Wick.orderedSource, Wick.product_apply, Complex.coe_smul]
  rfl

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ)

/-- The magnetic point vector in the original physical unit is exactly
the joint GNS distribution evaluated at the Wick-rotated configuration. -/
theorem magnetic_point {X : Config 2 n} (hX : Magnetic.Ordered X) :
    Magnetic.vector h X =
      point ((Wick.actualPair h.2.1.reconstruction).joint n) (wickRotate X) := by
  let P := Wick.actualPair h.2.1.reconstruction
  obtain ⟨u,hu⟩ := hX.exists_narrowing
  have hc (x : Config 2 n) (hx : Magnetic.Ordered x) :
      ContinuousAt (fun y => point (P.joint n) (wickRotate y)) x :=
    wick_continuousAt _ (IsingI.wickRotate_mem_forwardTube fun k => ⟨hx.1 k,fun _ h => hx.2 h⟩)
  exact tendsto_nhds_unique_of_eventuallyEq (Magnetic.tendsto_vector h hX hu)
    (Magnetic.tendsto_weight_smul hc hX hu) (.of_forall fun k => ordered_point P (u k))

theorem magnetic_label {Label : Type*} {J : JointField 2 (GNS.space R) Label}
    {W : JointDistribution 2 Label} (hJ : J.IsRegular) (hW : J.Represents W) {σ : Label}
    (hσ : ∀ v : List RealTest, J.vector (v.map fun f => (σ, JointField.complexify f)) =
      GNS.vector R v) {X : Config 2 n} (hX : Magnetic.Ordered X) :
    Magnetic.vector h X =
      point (distribution hJ hW (fun _ : Fin n => σ)) (wickRotate X) := by
  rw [original_distribution hJ hW hσ (Wick.actualPair h.2.1.reconstruction), magnetic_point h hX]

#check @source_point
#print axioms source_point
#check @ordered_point
#print axioms ordered_point
#check @magnetic_point
#print axioms magnetic_point
#check @magnetic_label
#print axioms magnetic_label

end StressTensor.IsingIII.OPE.Buffered.Tube
end
