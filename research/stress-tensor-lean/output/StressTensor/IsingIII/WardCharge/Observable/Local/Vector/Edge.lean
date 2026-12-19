module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Basic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Main

/-! The relative insertion has a weak edge on real tensor tests. Each
coefficient in the finite sum acts on the marked test only. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {n : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hY : Y.IsRegular) (hw : Y.Represents W) (hs : JointSpectralSupport W)
    (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (i : Fin n) (h : Time) (η : Space)

include hs

theorem branch_edge (r : Fin 10) (j : Fin 3) (b : Bool) :
    WeakEdge (point (branch hY hw τ l i h η r j b))
      (fun f => branch hY hw τ l i h η r j b (realTensor f)) := by
  constructor
  · intro L
    exact (point_weak_boundary _ (relative_vector_support hY hw hs l (τ 0 j) b i
      (window h η r j)) L).holo
  · exact relative_vector_weak_limit hY hw hs l (τ 0 j) b i (window h η r j)

/-- The energy and momentum components share a common marked slot.
Combine the two orders before multiplying the real test at that slot. -/
theorem vector_edge (k : Fin 10) :
    WeakEdge (vector hY hw τ l i h η k) (tested hY hw τ l i h η k) := by
  let V := branch hY hw τ l i h η
  have hd (j : Fin 3) (r : Fin 10) :
      WeakEdge (fun z => point (V r j false) z - point (V r j true) z)
        (fun f => V r j false (realTensor f) - V r j true (realTensor f)) := by
    have hb := branch_edge hY hw hs τ l i h η r j
    simpa only [V, neg_one_smul, sub_eq_add_neg] using (hb false).add ((hb true).smul (-1))
  have hm (j : Fin 3) := WeakEdge.sum Finset.univ
    (fun r _ => Polynomial.weighted_edge (hd j r) i k r)
  exact (WeakEdge.sum Finset.univ (fun j _ => hm j)).smul Complex.I

#check @branch_edge
#print axioms branch_edge
#check @vector_edge
#print axioms vector_edge

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
