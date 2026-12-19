module

public import StressTensor.IsingIII.RealTime.Joint.Continuation
public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary

/-! A mixed kernel can be indexed directly by its list of labels.
On every ordered Wick configuration it is the vacuum matrix element
of the physical factors at any prescribed cutting planes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

open QFTInfra.Foundation.Tube (forwardTube ForwardDirection)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.WightmanAxiom (approach HasBoundaryValue)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Continues orderedLabels orderedTube wickFactor)

variable {k m n : ℕ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

namespace Kernel

variable (D : Source h p ha) (M : Unit.Model μ R p)

def byLabel : Label → Letter R
  | none => magnetic h ha M
  | some a => stress D M a.1 a.2

def labelOp (l : Label) (y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Op R :=
  match l with
  | none => Chain.magnetic h ha M y hs ht
  | some a => D.gap M y a.1 a.2 hs ht

theorem split_labels (l : Fin n → Label) :
    ∃ k m : ℕ, ∃ i j : Fin k → Fin 3, ∃ e : Fin n ≃ Fin k ⊕ Fin m, l = orderedLabels i j e := by
  classical
  let P (u : Fin n) : Prop := ∃ a : Index, l u = some a
  let A := {u : Fin n // P u}
  let B := {u : Fin n // ¬P u}
  let L := Fintype.equivFin A
  let R := Fintype.equivFin B
  let e := (Equiv.sumCompl P).symm.trans (Equiv.sumCongr L R)
  let I (a : Fin (Fintype.card A)) := Classical.choose (L.symm a).property
  refine ⟨_,_,fun a => (I a).1,fun a => (I a).2,e,?_⟩
  funext u
  by_cases hu : P u
  · have he : e u = Sum.inl (L ⟨u,hu⟩) := by
      simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hu]
      rfl
    rw [orderedLabels,he,Sum.elim_inl]
    change l u = some (I (L ⟨u,hu⟩))
    simp only [I,Equiv.symm_apply_apply]
    exact Classical.choose_spec hu
  · have he : e u = Sum.inr (R ⟨u,hu⟩) := by
      simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hu]
      rfl
    rw [orderedLabels,he,Sum.elim_inr]
    cases h : l u with
    | none => rfl
    | some a => exact (hu ⟨a,h⟩).elim

theorem byLabel_ordered (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) (u : Fin n) :
    byLabel D M (orderedLabels i j e u) = family D M i j e u := by
  unfold orderedLabels family
  cases e u <;> rfl

theorem labelOp_ordered (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) (u : Fin n)
    (y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    labelOp D M (orderedLabels i j e u) y hs ht = slot D M i j (e u) y hs ht := by
  unfold orderedLabels
  cases e u <;> rfl

theorem value_ordered (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) :
    value (fun u => byLabel D M (orderedLabels i j e u)) = mixed D M i j e :=
  congrArg value (funext (byLabel_ordered D M i j e))

variable (l : Fin n → Label)

theorem label_wick (X : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : Chain.Between X (Equiv.refl _) b) :
    value (fun u => byLabel D M (l u)) (wickRotate X) =
      ⟪GNS.vacuum R, (List.ofFn fun u =>
        labelOp D M (l u) (foot (X u)) (sub_pos.mpr (hb u).1)
          (sub_pos.mpr (hb u).2)).prod (GNS.vacuum R)⟫_ℂ := by
  obtain ⟨k,m,i,j,e,rfl⟩ := split_labels l
  rw [value_ordered]
  have he := mixed_real D M i j e _ (s := fun u => X u 0 - b u.castSucc)
    (t := fun u => b u.succ - X u 0) (fun u => sub_pos.mpr (hb u).1)
    (fun u => sub_pos.mpr (hb u).2) (wick_gaps X b)
  simpa only [foot_join, join_zero, neg_zero, (evolution R).zero, one_mul, mul_one,
    labelOp_ordered] using! he

theorem label_hasBoundaryValue :
    HasBoundaryValue (value (fun u => byLabel D M (l u))) (D.wightman M n l) := by
  obtain ⟨k,m,i,j,e,rfl⟩ := split_labels l
  rw [value_ordered]
  exact mixed_hasBoundaryValue D M i j e

theorem label_boundary :
    UniqueCFT.Tube.Boundary (value (fun u => byLabel D M (l u))) (D.wightman M n l) :=
  ⟨differentiable_forward _,fun F _ => label_hasBoundaryValue D M l F⟩

theorem label_point {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    OPE.Buffered.Tube.point (D.wightman M n l) z = value (fun u => byLabel D M (l u)) z :=
  OPE.Buffered.Tube.eq_of_boundary (OPE.Buffered.Tube.joint_boundary (D.joint_spectral M) n l)
    (label_boundary D M l) hz

end Kernel
end StressTensor.IsingIII.RealTime
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Kernel.ordered_letter
#check @StressTensor.IsingIII.RealTime.Kernel.ordered_wightman
#check @StressTensor.IsingIII.RealTime.Kernel.mixed_tendsto
#check @StressTensor.IsingIII.RealTime.Kernel.approach_displace
#check @StressTensor.IsingIII.RealTime.Kernel.approach_tendsto
#check @StressTensor.IsingIII.RealTime.Kernel.mixed_hasBoundaryValue
#check @StressTensor.IsingIII.RealTime.Kernel.mixed_boundary
#check @StressTensor.IsingIII.RealTime.Kernel.mixed_growth
#check @StressTensor.IsingIII.RealTime.Source.continuation
#check @StressTensor.IsingIII.RealTime.Kernel.byLabel
#check @StressTensor.IsingIII.RealTime.Kernel.labelOp
#check @StressTensor.IsingIII.RealTime.Kernel.split_labels
#check @StressTensor.IsingIII.RealTime.Kernel.byLabel_ordered
#check @StressTensor.IsingIII.RealTime.Kernel.labelOp_ordered
#check @StressTensor.IsingIII.RealTime.Kernel.value_ordered
#check @StressTensor.IsingIII.RealTime.Kernel.label_wick
#check @StressTensor.IsingIII.RealTime.Kernel.label_hasBoundaryValue
#check @StressTensor.IsingIII.RealTime.Kernel.label_boundary
#check @StressTensor.IsingIII.RealTime.Kernel.label_point

#print axioms StressTensor.IsingIII.RealTime.Kernel.ordered_letter
#print axioms StressTensor.IsingIII.RealTime.Kernel.ordered_wightman
#print axioms StressTensor.IsingIII.RealTime.Kernel.mixed_tendsto
#print axioms StressTensor.IsingIII.RealTime.Kernel.approach_displace
#print axioms StressTensor.IsingIII.RealTime.Kernel.approach_tendsto
#print axioms StressTensor.IsingIII.RealTime.Kernel.mixed_hasBoundaryValue
#print axioms StressTensor.IsingIII.RealTime.Kernel.mixed_boundary
#print axioms StressTensor.IsingIII.RealTime.Kernel.mixed_growth
#print axioms StressTensor.IsingIII.RealTime.Source.continuation
#print axioms StressTensor.IsingIII.RealTime.Kernel.byLabel
#print axioms StressTensor.IsingIII.RealTime.Kernel.labelOp
#print axioms StressTensor.IsingIII.RealTime.Kernel.split_labels
#print axioms StressTensor.IsingIII.RealTime.Kernel.byLabel_ordered
#print axioms StressTensor.IsingIII.RealTime.Kernel.labelOp_ordered
#print axioms StressTensor.IsingIII.RealTime.Kernel.value_ordered
#print axioms StressTensor.IsingIII.RealTime.Kernel.label_wick
#print axioms StressTensor.IsingIII.RealTime.Kernel.label_hasBoundaryValue
#print axioms StressTensor.IsingIII.RealTime.Kernel.label_boundary
#print axioms StressTensor.IsingIII.RealTime.Kernel.label_point
