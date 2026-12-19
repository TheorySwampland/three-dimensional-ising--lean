module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Vector.Pair

/-! At a separating plane the Ward left word is reflected and reversed.
The scalar distribution keeps the original order of all labels and uses
an absolute time origin. Its coefficient still uses the cut coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Insertion

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open OPE.Buffered.Tube
open Current (Time Space)
open scoped Topology SchwartzMap InnerProductSpace

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hY : Y.IsRegular) (hw : Y.Represents W) (hs : JointSpectralSupport W)
    (τ : JointField.TensorLabel 2 Λ)

include hs in
theorem vector_cut (n m : ℕ) (l : Fin (n + m) → Λ) (x : Config 2 (n + m))
    (hx : StrictMono (fun i => x i 0)) (a : ℝ)
    (hl : ∀ i : Fin n, x (Fin.castAdd m i) 0 < a)
    (hr : ∀ j : Fin m, a < x (Fin.natAdd n j) 0)
    (i : Fin m) (h : Time) (η : Space) (k : Fin 10) :
    let L := vectors hY hw n (fun i => Y.adjoint (l (Fin.castAdd m i.rev)))
      (wickRotate fun i : Fin n =>
        let y := x (Fin.castAdd m i.rev)
        ![a - y 0, y 1, y 2])
    let d := Block.origin x
    let w := wickRotate (Block.future a (x ∘ Fin.natAdd n))
    ⟪L, vector hY hw τ (fun j => l (Fin.natAdd n j)) i h η k w⟫_ℂ =
      scalar W τ l (Fin.natAdd n i) h η k (wickRotate (Block.future d x)) (w i) := by
  let A : Block Λ := ⟨n, fun j => l (Fin.castAdd m j), fun j => x (Fin.castAdd m j)⟩
  let B : Block Λ := ⟨m, fun j => l (Fin.natAdd n j), fun j => x (Fin.natAdd n j)⟩
  have hA : A.Before a := ⟨fun i j hij =>
    hx (show Fin.castAdd m i < Fin.castAdd m j from hij), hl⟩
  have hB : B.After a := ⟨fun i j hij =>
    hx (show Fin.natAdd n i < Fin.natAdd n j from Nat.add_lt_add_left hij n), hr⟩
  have hc : splice (wickRotate (Block.past a A.x)) (wickRotate (Block.future a B.x))
      (Block.correction a (Block.origin x)) ∈ forwardTube 2 (n + m) := by
    rw [Block.splice_future]
    simpa only [A, B, Fin.append_castAdd_natAdd] using
      (Block.Strict.after (A := ⟨n + m, l, x⟩) hx).mem
  have he := vector_inner hY hw hs τ (Block.adjoint Y A) B.label i h η k hA.mem hB.mem hc
  rw [Block.label_join hY, Block.splice_future] at he
  simp only [Block.append_eq, A, B, Fin.append_castAdd_natAdd, ← cut_past] at he
  exact he

#check @vector_cut
#print axioms vector_cut

end StressTensor.IsingIII.WardCharge.Observable.Local.Insertion
end
