module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slice.Geometry
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Continuation
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanTubeIdentity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Evaluate the time slice at nonzero imaginary time. In the sorted
word the marked insertion is next to its anchor. Permuting it to the
front preserves both its component and its Euclidean location. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slice

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube OPE.Buffered.Tube
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology

variable {n : ℕ} {Λ : Type*} {i : Fin n} {z : Position n} {r : ℝ}

open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel)

variable {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ} {x : Config 2 n} {d t : ℝ}

theorem placed_wick (b : Bool) (i : Fin n) (d : ℝ) (x : Config 2 n) (t : ℝ) (y : Place) :
    placed b i (wickRotate (Block.future d x)) ((t : ℂ) * Complex.I) y =
      wickRotate (Block.future d ((slot b i).insertNth (x i + Plane.join t y) x)) := by
  funext j k
  cases j using Fin.succAboveCases (slot b i) with
  | x =>
    have h₁ : Plane.join t y 1 = y 0 := Plane.join_succ t y 0
    have h₂ : Plane.join t y 2 = y 1 := Plane.join_succ t y 1
    simp only [placed, Fin.insertNth_apply_same, Pi.add_apply, wickRotate, Block.future]
    fin_cases k <;> simp [h₁, h₂] <;> ring
  | p j =>
    simp only [placed, Fin.insertNth_apply_succAbove, wickRotate, Block.future]

private theorem after_of_wick (A : Block Λ) (d : ℝ)
    (h : wickRotate (Block.future d A.x) ∈ forwardTube 2 A.size) : A.After d := by
  rw [IsingI.forwardTube_eq] at h
  have ho : Block.future d A.x ∈ orderedPositiveTimeRegion 2 A.size :=
    mem_orderedPositiveTimeRegion_of_wickRotate_mem_forwardTube (x := Block.future d A.x) h
  constructor
  · intro j k hjk
    simpa only [Block.future_time, sub_lt_sub_iff_right] using (ho j).2 k hjk
  · intro j
    simpa only [Block.future_time, sub_pos] using (ho j).1

private theorem point_read (hS : JointSpectralSupport W) (hr : Reads W K)
    (A : Block Λ) (hA : A.After d) :
    point (W A.size A.label) (wickRotate (Block.future d A.x)) = K A.size A.label A.x :=
  (wick_at hS A.label A.x d hA.2 hA.1).symm.trans
    ((ordered_read hS A hA.1).trans (hr A hA.1).symm)

/-- At any admissible imaginary displacement the kernel is the same
component of the Euclidean continuation, with the extra label first. -/
theorem kernel_eq_of_mem (hS : JointSpectralSupport W) (hK : IsContinuation W K)
    (hr : Reads W K) (l : Fin n → Λ) (a : Λ)
    (hm : Admissible i (wickRotate (Block.future d x)) r)
    (ht : |t| < r) (ht₀ : t ≠ 0) (y : Place) :
    Bridge.kernel W l a i (wickRotate (Block.future d x)) ((t : ℂ) * Complex.I) y =
      K (n+1) (Fin.cons a l) (Fin.cons (x i + Plane.join t y) x) := by
  have hq : (t : ℂ) * Complex.I ∈ Side.offAxis r := by
    exact ⟨by simpa [norm_mul] using ht, by simpa using ht₀⟩
  let b := decide (0 < ((t : ℂ) * Complex.I).im)
  let j := slot b i
  let A : Block Λ := ⟨n+1, j.insertNth a l, j.insertNth (x i + Plane.join t y) x⟩
  have ha : A.After d := by
    apply after_of_wick
    have h := hm _ hq y
    rw [placed_wick] at h
    exact h
  have hi : Function.Injective A.x := fun _ _ h => ha.1.injective (congrFun h 0)
  have he := hK.permutation A.size A.label A.x hi j.cycleRange.symm
  simp only [A, Fin.insertNth_comp_cycleRange_symm] at he
  rw [kernel_apply, placed_wick]
  exact (point_read hS hr A ha).trans he.symm

/-- The origin may be any real time before the outer word. The same
radius works for all spatial points and both signs of time. -/
theorem kernel_eq (hS : JointSpectralSupport W) (hK : IsContinuation W K)
    (hr : Reads W K) (l : Fin n → Λ) (a : Λ) (i : Fin n)
    (hx : StrictMono fun j => x j 0) (hd : ∀ j, d < x j 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → t ≠ 0 → ∀ y : Place,
      Bridge.kernel W l a i (wickRotate (Block.future d x)) ((t : ℂ) * Complex.I) y =
        K (n+1) (Fin.cons a l) (Fin.cons (x i + Plane.join t y) x) := by
  have hz : wickRotate (Block.future d x) ∈ forwardTube 2 n :=
    Block.After.mem (A := ⟨n,l,x⟩) ⟨hx,hd⟩
  obtain ⟨r,hr₀,hm⟩ := exists_radius i hz
  exact ⟨r,hr₀,fun _ ht ht₀ => kernel_eq_of_mem hS hK hr l a hm ht ht₀⟩

#check @placed_wick
#print axioms placed_wick
#check @kernel_eq_of_mem
#print axioms kernel_eq_of_mem
#check @kernel_eq
#print axioms kernel_eq

end StressTensor.IsingIII.WardCharge.Observable.Local.Slice
end
