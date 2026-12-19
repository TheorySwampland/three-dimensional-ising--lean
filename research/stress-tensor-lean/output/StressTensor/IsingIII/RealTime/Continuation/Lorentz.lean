module

public import StressTensor.IsingIII.RealTime.Continuation.Generator
import StressTensor.IsingIII.RealTime.Lorentz.Generation

/-! The physical lower-index rule is a transpose congruence.
Composition keeps the order of the point maps and reverses the order
of the two transposes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Continuation

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology

open Candidate (act liftMatrix properMatrix act_mem)

#check @Lorentz.generated_exp
#check @Matrix.mulVec_mulVec
#check @Matrix.transpose_mul

variable {n : ℕ} {W : Candidate.Word n} {L M : Matrix (Fin 3) (Fin 3) ℝ}

def components (W : Candidate.Word n) (Z : ComplexConfig 2 n) :
    Matrix (Fin 3) (Fin 3) ℂ := fun i j => W i j Z

theorem pull_entry (W : Candidate.Word n) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (a c : Fin 3) (Z : ComplexConfig 2 n) :
    pull W A a c Z = (Aᵀ * components W (act A Z) * A) a c := by
  rw [pull, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold components
  ring

theorem Covariant.matrix (h : Covariant W L) {Z : ComplexConfig 2 n}
    (hZ : Z ∈ forwardTube 2 n) :
    components W Z = (liftMatrix L)ᵀ * components W (act (liftMatrix L) Z) * liftMatrix L := by
  apply Matrix.ext
  intro i j
  exact (h Z hZ i j).trans (pull_entry _ _ _ _ _)

theorem liftMatrix_mul (L M : Matrix (Fin 3) (Fin 3) ℝ) :
    liftMatrix (L * M) = liftMatrix L * liftMatrix M := by
  apply Matrix.ext
  intro i j
  simp [liftMatrix, Matrix.mul_apply]

theorem act_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) (Z : ComplexConfig 2 n) :
    act (A * B) Z = act A (act B Z) := by
  funext k
  simp [act, mulVec_mulVec]

theorem Covariant.mul (hL : Covariant W L) (hM : Covariant W M)
    (hp : IsProperOrthochronous M) : Covariant W (L * M) := by
  intro Z hZ a c
  have hzM : act (liftMatrix M) Z ∈ forwardTube 2 n := act_mem (properMatrix M hp) hZ
  rw [pull_entry, liftMatrix_mul, act_mul, transpose_mul]
  change components W Z a c = _
  rw [hM.matrix hZ, hL.matrix hzM]
  simp only [Matrix.mul_assoc]

/-- From local rotations of the ordered Wick values to real Lorentz
covariance everywhere in the tube. -/
theorem lorentz (hW : ∀ a c, DifferentiableOn ℂ (W a c) (forwardTube 2 n))
    (h : WickRotates W) (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L)
    (Z : ComplexConfig 2 n) (hZ : Z ∈ forwardTube 2 n) (a c : Fin 3) :
    W a c Z = ∑ r, ∑ s, ((L r a : ℂ) * (L s c : ℂ)) *
      W r s (act (liftMatrix L) Z) :=
  Lorentz.generated_exp (Covariant W) (h.boost hW) (h.spatial hW)
    (fun _ _ _ hp hA hB => hA.mul hB hp) hL Z hZ a c

#check @StressTensor.IsingIII.RealTime.Continuation.components
#check @StressTensor.IsingIII.RealTime.Continuation.pull_entry
#check @StressTensor.IsingIII.RealTime.Continuation.Covariant.matrix
#check @StressTensor.IsingIII.RealTime.Continuation.liftMatrix_mul
#check @StressTensor.IsingIII.RealTime.Continuation.act_mul
#check @StressTensor.IsingIII.RealTime.Continuation.Covariant.mul
#check @StressTensor.IsingIII.RealTime.Continuation.lorentz

#print axioms StressTensor.IsingIII.RealTime.Continuation.components
#print axioms StressTensor.IsingIII.RealTime.Continuation.pull_entry
#print axioms StressTensor.IsingIII.RealTime.Continuation.Covariant.matrix
#print axioms StressTensor.IsingIII.RealTime.Continuation.liftMatrix_mul
#print axioms StressTensor.IsingIII.RealTime.Continuation.act_mul
#print axioms StressTensor.IsingIII.RealTime.Continuation.Covariant.mul
#print axioms StressTensor.IsingIII.RealTime.Continuation.lorentz

end StressTensor.IsingIII.RealTime.Continuation
end
