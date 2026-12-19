module

public import StressTensor.IsingIII.RealTime.Joint.Continuation
public import StressTensor.IsingIII.RealTime.Continuation.Lorentz
public import StressTensor.IsingIII.RealTime.Transport.Action
public import StressTensor.Sampling

/-! A single stress in an arbitrary ordered list of magnetic fields.
The labelling permutation is kept fixed when varying all coordinates,
so rotations and dilations act on both lists in the same order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Marked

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

variable {n : ℕ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

open QFTInfra.OsterwalderSchraderAxiom (orderedPositiveTimeRegion)
open QFTInfra.Foundation.Minkowski (IsProperOrthochronous metricAdjoint)
open UniqueCFT.Radial (planeTurn)
open Primary.Frame (rotation rotation_apply rotation_orthogonal)

/-- Sending the prescribed index to the sole tensor position. -/
def order (k : Fin (n+1)) : Fin (n+1) ≃ Fin 1 ⊕ Fin n :=
  (Equiv.swap k (Fin.last n)).trans
    ((finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)).symm.trans (Equiv.sumComm _ _))

theorem order_at (k : Fin (n+1)) : order k k = Sum.inl 0 := by simp [order]

theorem order_other {k u : Fin (n+1)} (h : u ≠ k) : ∃ j, order k u = Sum.inr j := by
  cases he : order k u with
  | inr j => exact ⟨j,rfl⟩
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    exact (h ((order k).injective (by rw [he,hi,order_at]))).elim

theorem labels (k : Fin (n+1)) (a b : Fin 3) :
    orderedLabels (fun _ => a) (fun _ => b) (order k) = Transport.mark k a b := by
  funext u
  by_cases hu : u = k
  · subst u
    simp only [orderedLabels,order_at,Sum.elim_inl,Transport.mark,ite_true]
    rfl
  obtain ⟨j,hj⟩ := order_other hu
  simp only [orderedLabels,hj,Sum.elim_inr,Transport.mark,hu,ite_false]

def rest (k : Fin (n+1)) (Y : Config 2 (n+1)) : Config 2 n :=
  fun r => Y ((order k).symm (Sum.inr r))

theorem assemble (k : Fin (n+1)) (Y : Config 2 (n+1)) :
    (fun u => Sum.elim (fun _ : Fin 1 => Y k) (rest k Y) (order k u)) = Y := by
  funext u
  by_cases hu : u = k
  · subst u
    rw [order_at,Sum.elim_inl]
  obtain ⟨j,hj⟩ := order_other hu
  rw [hj,Sum.elim_inr,rest,← hj,Equiv.symm_apply_apply]

theorem separated (k : Fin (n+1)) {Y : Config 2 (n+1)}
    (ht : StrictMono (fun u => Y u 0)) :
    IsSeparated (fun _ : Fin 1 => Y k) (rest k Y) := by
  have hi : Function.Injective Y := fun _ _ he => ht.injective (congrFun he 0)
  refine separated_iff.mpr ⟨Function.injective_of_subsingleton _,?_,?_⟩
  · exact hi.comp ((order k).symm.injective.comp Sum.inr_injective)
  intro _ j he
  have he' : k = (order k).symm (Sum.inr j) := hi he
  have hx := congrArg (order k) he'
  rw [order_at, Equiv.apply_symm_apply] at hx
  contradiction

variable (D : Source h p ha) (M : Unit.Model μ R p) (k : Fin (n+1))

def kernel : Candidate.Word (n+1) :=
  fun i j => Kernel.mixed D M (fun _ => i) (fun _ => j) (order k)

theorem holomorphic (i j : Fin 3) :
    DifferentiableOn ℂ (kernel D M k i j) (forwardTube 2 (n+1)) :=
  Kernel.mixed_forward D M _ _ _

theorem hasBoundaryValue (i j : Fin 3) :
    HasBoundaryValue (kernel D M k i j) (D.wightman M (n+1) (Transport.mark k i j)) := by
  rw [← labels]
  exact Kernel.mixed_hasBoundaryValue D M _ _ _

theorem integrable (i j : Fin 3) (F : Test 2 (n+1)) {η : Config 2 (n+1)}
    (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => kernel D M k i j (approach x η ε) * F x) := by
  have ht := Kernel.mixed_integrable D M (fun _ => i) (fun _ => j) (order k) F
    (Kernel.ordered_of_forward (IsingI.approach_mem_forwardTube hη hε 0))
  refine ht.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Kernel.approach_displace]
  exact mul_comm _ _

variable (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)

include hℓ hT

theorem wick_kernel (i j : Fin 3) {Y : Config 2 (n+1)}
    (ht : StrictMono (fun u => Y u 0)) :
    kernel D M k i j (wickRotate Y) =
      phase i j * (T.kernel 1 n (fun _ => Y k) (rest k Y) (fun _ => component i j) : ℂ) := by
  have hu : StrictMono (fun u => Sum.elim (fun _ : Fin 1 => Y k) (rest k Y) (order k u) 0) := by
    exact (show (fun u => Sum.elim (fun _ : Fin 1 => Y k) (rest k Y) (order k u) 0) =
      fun u => Y u 0 from funext fun u => congrFun (congrFun (assemble k Y) u) 0).symm ▸ ht
  have he := Kernel.mixed_kernel D M (fun _ => i) (fun _ => j) (order k) hℓ hT
    (fun _ => Y k) (rest k Y) hu
  rw [assemble,Fin.prod_univ_one] at he
  exact he

theorem wick_read (i j : Fin 3) {Y : Config 2 (n+1)}
    (ht : StrictMono (fun u => Y u 0)) :
    Continuation.wick (kernel D M k) i j Y =
      (T.kernel 1 n (fun _ => Y k) (rest k Y) (fun _ => component i j) : ℂ) := by
  rw [Continuation.wick, wick_kernel D M k hℓ hT i j ht, ← mul_assoc, ← Candidate.b_conj_phase,
    Candidate.b_phase,one_mul]

end StressTensor.IsingIII.RealTime.Marked
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Marked.order
#check @StressTensor.IsingIII.RealTime.Marked.order_at
#check @StressTensor.IsingIII.RealTime.Marked.order_other
#check @StressTensor.IsingIII.RealTime.Marked.labels
#check @StressTensor.IsingIII.RealTime.Marked.rest
#check @StressTensor.IsingIII.RealTime.Marked.assemble
#check @StressTensor.IsingIII.RealTime.Marked.separated
#check @StressTensor.IsingIII.RealTime.Marked.kernel
#check @StressTensor.IsingIII.RealTime.Marked.holomorphic
#check @StressTensor.IsingIII.RealTime.Marked.hasBoundaryValue
#check @StressTensor.IsingIII.RealTime.Marked.integrable
#check @StressTensor.IsingIII.RealTime.Marked.wick_kernel
#check @StressTensor.IsingIII.RealTime.Marked.wick_read

#print axioms StressTensor.IsingIII.RealTime.Marked.order
#print axioms StressTensor.IsingIII.RealTime.Marked.order_at
#print axioms StressTensor.IsingIII.RealTime.Marked.order_other
#print axioms StressTensor.IsingIII.RealTime.Marked.labels
#print axioms StressTensor.IsingIII.RealTime.Marked.rest
#print axioms StressTensor.IsingIII.RealTime.Marked.assemble
#print axioms StressTensor.IsingIII.RealTime.Marked.separated
#print axioms StressTensor.IsingIII.RealTime.Marked.kernel
#print axioms StressTensor.IsingIII.RealTime.Marked.holomorphic
#print axioms StressTensor.IsingIII.RealTime.Marked.hasBoundaryValue
#print axioms StressTensor.IsingIII.RealTime.Marked.integrable
#print axioms StressTensor.IsingIII.RealTime.Marked.wick_kernel
#print axioms StressTensor.IsingIII.RealTime.Marked.wick_read
