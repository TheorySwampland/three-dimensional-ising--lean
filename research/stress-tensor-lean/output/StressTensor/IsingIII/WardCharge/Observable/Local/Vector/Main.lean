module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Vector.Edge
public import StressTensor.IsingIII.WardCharge.Observable.Local.Vector.Cut

/-! Boundary data for the original spectral word and for each of its
marked insertions use the same compact real tensor tests. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open QFTInfra.WightmanAxiom QFTModel.Ising3D OPE.Buffered.Tube

variable {n : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}

theorem word_edge (hY : Y.IsRegular) (hw : Y.Represents W) (hs : JointSpectralSupport W)
    (l : Fin n → Λ) :
    WeakEdge (vectors hY hw n l)
      (fun f => Y.wordVector l (fun i => JointField.complexify (f i))) := by
  have h := hasVectorBoundary hY hw hs
  exact ⟨h.1 n l, h.2 n l⟩

#check @word_edge
#print axioms word_edge

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
