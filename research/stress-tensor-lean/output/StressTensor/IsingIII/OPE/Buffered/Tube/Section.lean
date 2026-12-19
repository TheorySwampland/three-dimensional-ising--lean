module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Block
import Mathlib.Tactic.Ring

/-! An ordinary joint field on a common invariant domain has a single
Euclidean reading across any strictly separating time plane. The
entire word is translated only to place its first point in the
absolute tube. Both side vectors use times measured from the cut. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open UniqueCFT UniqueCFT.GNS.Spectrum

namespace Block

variable {Λ : Type*} {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    {a b : ℝ} {L M R : Block Λ}

/-- An absolute tube evaluation of the full word, in its real-time basis. -/
def read (W : JointDistribution 2 Λ) (A : Block Λ) : ℂ :=
  point (W A.size A.label) (wickRotate (future (origin A.x) A.x))

def adjoint (J : JointField 2 H Λ) (A : Block Λ) : Fin A.size → Λ :=
  fun i => J.adjoint (A.label i.rev)

theorem label_join (hJ : J.IsRegular) (L R : Block Λ) :
    pairLabels J (adjoint J L) R.label = (L ++ R).label := by
  change _ = Fin.append L.label R.label
  have he : ∀ l, J.adjoint (J.adjoint l) = l := hJ.involutive
  simp only [pairLabels, adjoint, Fin.rev_rev, he]

/-- The common imaginary translation from the plane at time a to the
absolute tube with time origin d. -/
def correction (a d : ℝ) : Fin 3 → ℂ :=
  fun j => if j = 0 then Complex.I * ((a : ℂ) - d) else 0

theorem splice_future (a d : ℝ) (X : Config 2 n) (Y : Config 2 m) :
    splice (wickRotate (past a X)) (wickRotate (future a Y)) (correction a d) =
      wickRotate (future d (Fin.append X Y)) := by
  funext i j
  cases i using Fin.addCases with
  | left i =>
    by_cases hj : j = 0 <;>
      simp [splice, wickRotate, past, future, correction, Wick.timeMirror_apply,
        QFTInfra.OsterwalderSchraderAxiom.timeReflection, Radial.axis, hj]
    ring
  | right i =>
    by_cases hj : j = 0 <;>
      simp [splice, wickRotate, future, correction, Radial.axis, hj]
    ring

variable [CompleteSpace H] (hJ : J.IsRegular) (hW : J.Represents W)

/-- A right word creates a vector in the given Hilbert space. -/
def right (a : ℝ) (R : Block Λ) : H :=
  point (distribution hJ hW R.label) (wickRotate (future a R.x))

/-- For a left word the reflection and reversal are applied to the
points, and the labels also acquire their adjoints. -/
def left (a : ℝ) (L : Block Λ) : H :=
  point (distribution hJ hW (adjoint J L)) (wickRotate (past a L.x))

/-- Single-cut identity, including the cases of vacuum sides. -/
theorem cut (hs : JointSpectralSupport W) (hL : L.Before a) (hR : R.After a) :
    read W (L ++ R) = ⟪left hJ hW a L, right hJ hW a R⟫_ℂ := by
  let d := origin (Fin.append L.x R.x)
  have hg : splice (wickRotate (past a L.x)) (wickRotate (future a R.x)) (correction a d) ∈
      forwardTube 2 (L.size + R.size) := by
    rw [splice_future]
    exact (strict_append hL hR).after.mem
  have he := joint_point_inner hJ hW hs (adjoint J L) R.label hL.mem hR.mem hg
  rw [splice_future, label_join hJ] at he
  exact he.symm

/-- Cut before the middle word. Only the vector on the right includes it. -/
theorem cut_before (hs : JointSpectralSupport W) (hab : a < b)
    (hL : L.Before a) (hM : M.Between a b) (hR : R.After b) :
    read W (L ++ (M ++ R)) = ⟪left hJ hW a L, right hJ hW a (M ++ R)⟫_ℂ :=
  cut hJ hW hs hL (hR.append hM hab)

/-- Cut after the very same middle word. -/
theorem cut_after (hs : JointSpectralSupport W) (hab : a < b)
    (hL : L.Before a) (hM : M.Between a b) (hR : R.After b) :
    read W (L ++ (M ++ R)) = ⟪left hJ hW b (L ++ M), right hJ hW b R⟫_ℂ := by
  rw [← append_assoc]
  exact cut hJ hW hs (hL.append hM hab) hR

#check @splice_future
#print axioms splice_future
#check @cut
#print axioms cut
#check @cut_before
#print axioms cut_before
#check @cut_after
#print axioms cut_after

end Block

end StressTensor.IsingIII.OPE.Buffered.Tube
end
