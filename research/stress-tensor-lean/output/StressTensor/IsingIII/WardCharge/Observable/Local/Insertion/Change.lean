module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Expansion
public import StressTensor.IsingIII.WardCharge.Observable.Local.Pair.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.Vector.Main

/-! On compact real words a single absolute window realizes the marked
vector. Its value on all such words determines the continuation through
the diagonal closed subspace. No uniform support of the external words
is required for this comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {n m : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
variable {τ : JointField.TensorLabel 2 Λ} {h h' : Time} {η η' : Space}
    {z : Position n} (hY : Y.IsRegular) (hw : Y.Represents W)

/-- Replace the relative window by any fixed one covering the marked
letter. The other letters need not be localized in that region. -/
theorem tested_eq_variation (ht : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (l : Fin n → Λ) (i : Fin n) (k : Fin 10) (f : Fin n → RealTest)
    (hf : HasCompactSupport ⇑(f i)) (hu : Current.Admissible {0} h η)
    (hv : Current.Admissible (tsupport ⇑(f i)) h' η') :
    let A := fun j => Y.act (l j) (JointField.complexify (f j))
    let Q := Contract.charge Y τ k h' η'
    tested hY hw τ l i h η k f =
      ((List.ofFn (Function.update A i (variation Q (A i)))).prod Y.vacuum).val := by
  refine ext_inner_left ℂ fun ξ => ?_
  rw [Contract.tested_eq_joint]
  refine Pair.relative_variation hY hw τ ξ l i (fun a => JointField.complexify (f a))
    (Contract.realBasis k) ht hl (Contract.realBasis_temperate k)
    (Contract.realBasis_killing k) ?_ hu ?_
  · change IsCompact (tsupport ⇑(JointField.complexify (f i)))
    rw [Contract.complexify_support]
    exact hf
  · rwa [Contract.complexify_support]

theorem tested_eq (ht : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (l : Fin n → Λ) (i : Fin n) (k : Fin 10) (f : Fin n → RealTest)
    (hf : HasCompactSupport ⇑(f i)) (hu : Current.Admissible {0} h η)
    (hv : Current.Admissible {0} h' η') :
    tested hY hw τ l i h η k f = tested hY hw τ l i h' η' k f := by
  obtain ⟨θ,hθ⟩ := Contract.exists_space hf.isCompact.isBounded hu.time hu.mass
  exact (tested_eq_variation hY hw ht hl l i k f hf hu hθ).trans
    (tested_eq_variation hY hw ht hl l i k f hf hv hθ).symm

/-- Window independence holds on the full vector tube, not only
after contraction with a fixed vacuum bra. -/
theorem vector_eq (hs : JointSpectralSupport W) (ht : Y.ConservedTensor τ) (hl : Y.IsLocal)
    (l : Fin n → Λ) (i : Fin n) (k : Fin 10) (hz : z ∈ forwardTube 2 n)
    (hu : Current.Admissible {0} h η) (hv : Current.Admissible {0} h' η') :
    vector hY hw τ l i h η k z = vector hY hw τ l i h' η' k z := by
  let D := ContinuousLinearMap.fst ℂ H H - ContinuousLinearMap.snd ℂ H H
  apply sub_eq_zero.mp
  exact (vector_edge hY hw hs τ l i h η k).mem_closed
    (vector_edge hY hw hs τ l i h' η' k) D.ker D.isClosed_ker
    (fun f hf => sub_eq_zero.mpr (tested_eq hY hw ht hl l i k f (hf i) hu hv)) hz

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
