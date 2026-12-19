module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Original
public import UniqueCFT.Conformal.Radial.LineGeometry
public import UniqueCFT.Field.Spectrum.Mirror
import Mathlib.Tactic.Linarith

/-! Finite ordered lists of labeled Euclidean insertions. The length
is part of the word so that the same three blocks can be cut on either
side of the middle block without reindexing the scalar distribution. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open UniqueCFT UniqueCFT.GNS.Spectrum

/-- A finite component list together with its Euclidean coordinates. -/
structure Block (Label : Type*) where
  size : ℕ
  label : Fin size → Label
  x : Config 2 size

namespace Block

variable {Label : Type*} {A B C : Block Label} {a b : ℝ}

instance : Append (Block Label) where
  append A B := ⟨A.size + B.size,Fin.append A.label B.label,Fin.append A.x B.x⟩

theorem append_eq (A B : Block Label) :
    A ++ B = ⟨A.size + B.size,Fin.append A.label B.label,Fin.append A.x B.x⟩ := rfl

theorem mk_cast {n m : ℕ} (e : n = m) (l : Fin m → Label) (x : Config 2 m) :
    mk n (l ∘ Fin.cast e) (x ∘ Fin.cast e) = mk m l x := by
  subst m
  rfl

theorem append_assoc (A B C : Block Label) : (A ++ B) ++ C = A ++ (B ++ C) := by
  simp only [append_eq, Fin.append_assoc, mk_cast]

def Strict (A : Block Label) : Prop := StrictMono fun i => A.x i 0
def Before (A : Block Label) (a : ℝ) : Prop := A.Strict ∧ ∀ i, A.x i 0 < a
def After (A : Block Label) (a : ℝ) : Prop := A.Strict ∧ ∀ i, a < A.x i 0
def Between (A : Block Label) (a b : ℝ) : Prop := A.After a ∧ A.Before b

theorem strict_append (hA : A.Before a) (hB : B.After a) : (A ++ B).Strict := by
  rw [append_eq]
  intro i j hij
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact hA.1 (show i < j from hij)
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact (hA.2 i).trans (hB.2 j)
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      change A.size + i.val < j.val at hij
      omega
    | right j =>
      simp only [Fin.append_right]
      change A.size + i.val < A.size + j.val at hij
      exact hB.1 (show i < j from Nat.lt_of_add_lt_add_left hij)

theorem Before.append (hA : A.Before a) (hB : B.Between a b) (hab : a < b) :
    (A ++ B).Before b := by
  refine ⟨strict_append hA hB.1, ?_⟩
  rw [append_eq]
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (hA.2 i).trans hab
  | right i =>
    simp only [Fin.append_right]
    exact hB.2.2 i

theorem After.append (hB : B.After b) (hA : A.Between a b) (hab : a < b) :
    (A ++ B).After a := by
  refine ⟨strict_append hA.2 hB, ?_⟩
  rw [append_eq]
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact hA.1.2 i
  | right i =>
    simp only [Fin.append_right]
    exact hab.trans (hB.2 i)

/-- Coordinates relative to a plane, on its future side. -/
def future (a : ℝ) (X : Config 2 n) : Config 2 n := fun k => X k - a • Radial.axis 0

/-- Reflect about the plane, reversing the order of the original insertions. -/
def past (a : ℝ) (X : Config 2 n) : Config 2 n :=
  fun k => Wick.timeMirror.motion (X k.rev - a • Radial.axis 0)

theorem future_time (a : ℝ) (X : Config 2 n) (k : Fin n) :
    future a X k 0 = X k 0 - a := by simp [future, Radial.axis]

theorem past_time (a : ℝ) (X : Config 2 n) (k : Fin n) :
    past a X k 0 = a - X k.rev 0 := by
  simp [past, Radial.axis, Wick.timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection]

theorem After.ordered (h : A.After a) : Magnetic.Ordered (future a A.x) := by
  simp only [Magnetic.Ordered, future_time]
  exact ⟨fun i => sub_pos.mpr (h.2 i),fun i j hij => sub_lt_sub_right (h.1 hij) _⟩

theorem Before.ordered (h : A.Before a) : Magnetic.Ordered (past a A.x) := by
  simp only [Magnetic.Ordered, past_time]
  exact ⟨fun i => sub_pos.mpr (h.2 i.rev), fun i j hij =>
    sub_lt_sub_left (h.1 (Fin.rev_lt_rev.mpr hij)) _⟩

theorem After.mem (h : A.After a) : wickRotate (future a A.x) ∈ forwardTube 2 A.size :=
  IsingI.wickRotate_mem_forwardTube fun i => ⟨h.ordered.1 i,fun _ hij => h.ordered.2 hij⟩

theorem Before.mem (h : A.Before a) : wickRotate (past a A.x) ∈ forwardTube 2 A.size :=
  IsingI.wickRotate_mem_forwardTube fun i => ⟨h.ordered.1 i,fun _ hij => h.ordered.2 hij⟩

/-- A common origin strictly before every point, including for the empty list. -/
def origin (X : Config 2 n) : ℝ := -(∑ k, |X k 0|) - 1

theorem origin_lt (X : Config 2 n) (k : Fin n) : origin X < X k 0 := by
  have h : |X k 0| ≤ ∑ j, |X j 0| := Finset.single_le_sum
    (f := fun j => |X j 0|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  unfold origin
  linarith only [h,neg_le_abs (X k 0)]

theorem Strict.after (h : A.Strict) : A.After (origin A.x) := ⟨h, origin_lt A.x⟩

#check @append_assoc
#print axioms append_assoc
#check @strict_append
#print axioms strict_append
#check @Before.append
#print axioms Before.append
#check @After.append
#print axioms After.append
#check @After.mem
#print axioms After.mem
#check @Before.mem
#print axioms Before.mem
#check @Strict.after
#print axioms Strict.after

end Block

end StressTensor.IsingIII.OPE.Buffered.Tube
end
