module

public import StressTensor.IsingIII.Assembly.Lattice
public import StressTensor.IsingIII.Assembly.Representation
import StressTensor.IsingIII.OPE.Buffered.Tube.WardCut
import StressTensor.IsingIII.RealTime.Kernel.Domain

/-! Identify the continued joint word with the prescribed mixed lattice
kernel. A common time shift takes the word into the absolute forward tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom (JointField JointDistribution WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label IsContinuation SeparatedKernel orderedLabels wickFactor orderedTube)
open OPE.Buffered.Tube (Block point reads_of_continuation eq_of_boundary joint_boundary)
open UniqueCFT

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {J : JointField 2 (GNS.space R) Label} {W : JointDistribution 2 Label}
    {K : SeparatedKernel Label} {k m n : ℕ}

#check @reads_of_continuation
#check @eq_of_boundary
#check @RealTime.Kernel.ordered_of_forward
#check @Block.After.mem

/-- For each interleaving, the continuation has the same normalization
and Wick factors as the given lattice tensor. -/
theorem ordered_reading (hL : LatticeWitness ν z μ Δ ℓ T C)
    (hF : FieldWitness R Δ T C J W) (hK : IsContinuation W K)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)
    (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y)
    (ht : StrictMono fun u => Sum.elim x y (e u) 0) :
    K n (orderedLabels i j e) (fun u => Sum.elim x y (e u)) =
      (∏ v, wickFactor (i v) (j v)) *
      (T.kernel k m x y (fun v => Matrix.single (i v) (j v) 1) : ℂ) := by
  let X : Config 2 n := fun u => Sum.elim x y (e u)
  let l := orderedLabels i j e
  let b := Block.origin X
  let A : Block Label := ⟨n, l, X⟩
  have hA : A.After b := ⟨ht, Block.origin_lt X⟩
  have he : (fun u => Sum.elim (Block.future b x) (Block.future b y) (e u)) =
      Block.future b X := by
    funext u
    unfold Block.future X
    cases e u <;> rfl
  have hm : StrictMono fun u => Sum.elim (Block.future b x) (Block.future b y) (e u) 0 := by
    intro u v huv
    change (fun w => Sum.elim (Block.future b x) (Block.future b y) (e w)) u 0 <
      (fun w => Sum.elim (Block.future b x) (Block.future b y) (e w)) v 0
    rw [he]
    exact hA.ordered.2 huv
  have shift (P : Fin k → Tensor) :
      T.kernel k m (Block.future b x) (Block.future b y) P = T.kernel k m x y P := by
    unfold Block.future
    simpa only [sub_eq_add_neg, Matrix.one_mulVec, one_smul,
      transform, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Real.one_rpow, one_mul]
      using (hL.stress.primary k m x y hs P).1 1 (-(b • Radial.axis 0)) 1 (by simp) one_pos
  obtain ⟨F, hhol, hb, hread⟩ := hF.realizes.continuation k m n i j e
  have hB : UniqueCFT.Tube.Boundary F (W n l) :=
    ⟨hhol.mono (fun _ => RealTime.Kernel.ordered_of_forward), fun f _ => hb f⟩
  refine (reads_of_continuation hF.original.spectral hK A hA.1).trans ?_
  change point (W n l) (wickRotate (Block.future b X)) = _
  have hmem : wickRotate (Block.future b X) ∈ forwardTube 2 n := hA.mem
  rw [eq_of_boundary (joint_boundary hF.original.spectral n l) hB hmem, ← he,
    hread _ _ hm, shift]

#check @ordered_reading
#print axioms ordered_reading

end StressTensor.IsingIII.Assembly
end
