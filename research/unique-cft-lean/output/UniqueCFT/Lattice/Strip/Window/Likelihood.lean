module

public import UniqueCFT.Entropy.Transfer.Pattern
public import UniqueCFT.Entropy.StatePin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional likelihoods of actual spin patterns. The four-kernel
identity uses two separated records on each side of a thin omitted
strip. No independence or finite-range Markov property of the plane is
assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Transfer

namespace Likelihood

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))

/-- Positivity on every cylinder, including at the observed pattern. -/
def Positive : Prop := ∀ {s : Finset ι} (p : Pattern s), 0 < weight ν p

def mass (S : Finset ι) (x : ι → Bool) := weight ν (readPattern S x)

def given (S E : Finset ι) (x : ι → Bool) := mass ν (S ∪ E) x / mass ν E x

/-- The cost of observing the additional record F in the prediction of
S from the earlier record E. -/
def ratio (S E F : Finset ι) (x : ι → Bool) := given ν S (E ∪ F) x / given ν S E x

/-- The joint density is evaluated on one sample drawn from the joint law. -/
def kernel (A B : Finset ι) (x : ι → Bool) :=
  density (pair ν A B) (readPattern A x) (readPattern B x)

omit [DecidableEq ι] in
theorem cylinder_eq (S : Finset ι) (x y : ι → Bool) :
    y ∈ cylinder (readPattern S x) ↔ ∀ i ∈ S, y i = x i := by
  change readPattern S y = readPattern S x ↔ _
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h _ i.prop⟩

theorem mass_union (A B : Finset ι) (x : ι → Bool) :
    mass ν (A ∪ B) x = pair ν A B (readPattern A x) (readPattern B x) := by
  unfold mass weight pair
  congr 1
  ext y
  simp only [Set.mem_inter_iff, cylinder_eq, Finset.mem_union]
  grind

theorem kernel_eq (A B : Finset ι) (x : ι → Bool) :
    kernel ν A B x = mass ν (A ∪ B) x / (mass ν A x * mass ν B x) := by
  rw [kernel, density, row_pair, col_pair, mass_union]
  rfl

variable {ν} (h : Positive ν)
include h

omit [DecidableEq ι] in
theorem mass_pos (A : Finset ι) (x : ι → Bool) : 0 < mass ν A x := h _

theorem given_pos (A B : Finset ι) (x : ι → Bool) : 0 < given ν A B x :=
  div_pos (mass_pos h _ _) (mass_pos h _ _)

theorem ratio_pos (A B F : Finset ι) (x : ι → Bool) : 0 < ratio ν A B F x :=
  div_pos (given_pos h _ _ _) (given_pos h _ _ _)

theorem kernel_pos (A B : Finset ι) (x : ι → Bool) : 0 < kernel ν A B x := by
  rw [kernel_eq]
  exact div_pos (mass_pos h _ _) (mul_pos (mass_pos h _ _) (mass_pos h _ _))

theorem given_eq_pinned (A B : Finset ι) (x : ι → Bool) :
    given ν A B x = weight (PinnedLaw ν (readPattern B x)) (readPattern A x) := by
  rw [given, mass_union, pair_comm, div_eq_iff (mass_pos h B x).ne', mul_comm]
  exact (weight_mul_pinned_apply _ _ _).symm

omit h in
theorem ratio_eq (S E F : Finset ι) (x : ι → Bool) :
    ratio ν S E F x =
      mass ν (S ∪ (E ∪ F)) x * mass ν E x / (mass ν (S ∪ E) x * mass ν (E ∪ F) x) := by
  unfold ratio given
  rw [div_div_div_eq, mul_comm (mass ν (E ∪ F) x)]

theorem chain (S T E F : Finset ι) (x : ι → Bool) :
    ratio ν (S ∪ T) E F x = ratio ν S E F x * ratio ν T (S ∪ E) F x := by
  simp only [ratio_eq, Finset.union_assoc, Finset.union_left_comm T S]
  have h₁ := (mass_pos h (S ∪ E) x).ne'
  have h₂ := (mass_pos h (S ∪ (E ∪ F)) x).ne'
  field_simp

/-- Cutting the conditioning record into two sides leaves four ordinary
kernels with the same positive separation. -/
theorem four (S L R F : Finset ι) (x : ι → Bool) :
    ratio ν S (L ∪ R) F x =
      kernel ν (S ∪ L) (R ∪ F) x * kernel ν L R x /
        (kernel ν (S ∪ L) R x * kernel ν L (R ∪ F) x) := by
  simp only [ratio_eq, kernel_eq, Finset.union_assoc]
  have h₁ := (mass_pos h (S ∪ L) x).ne'
  have h₂ := (mass_pos h (R ∪ F) x).ne'
  have h₃ := (mass_pos h L x).ne'
  have h₄ := (mass_pos h R x).ne'
  field_simp

end Likelihood

end UniqueCFT.StripWindow
end
