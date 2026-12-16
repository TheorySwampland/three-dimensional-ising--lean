module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt

/-!
# Square-root state of a binary random field

Finite restrictions involve joint cylinder probabilities. Enlarging the exterior
decreases each matrix entry by Cauchy-Schwarz. This will produce a canonical
density matrix on a finite region of an infinite field.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Matrix
open scoped Matrix

variable {ι : Type*} {s t u : Finset ι}

/-- A binary spin configuration on a finite set of sites. -/
abbrev Pattern (s : Finset ι) := ↥s → Bool

/-- Read a finite spin pattern out of a global configuration. -/
def readPattern (s : Finset ι) (ω : ι → Bool) : Pattern s := fun i => ω i

/-- The cylinder event of observing a specified finite pattern. -/
def cylinder (x : Pattern s) : Set (ι → Bool) := {ω | readPattern s ω = x}

theorem measurableSet_cylinder (x : Pattern s) : MeasurableSet (cylinder x) := by
  have hm : Measurable (readPattern s) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ι)
  exact hm (measurableSet_singleton x)

variable [DecidableEq ι]

/-- Product coordinates for a finite disjoint union. Keeping the total region
explicit avoids casts between different presentations of a union. -/
def split (hd : Disjoint s t) (hu : s ∪ t = u) : Pattern u ≃ Pattern s × Pattern t where
  toFun x :=
    (fun i => x ⟨i, hu ▸ Finset.mem_union_left t i.prop⟩,
     fun i => x ⟨i, hu ▸ Finset.mem_union_right s i.prop⟩)
  invFun xy i := if hi : (i : ι) ∈ s then xy.1 ⟨i, hi⟩ else
    xy.2 ⟨i, (Finset.mem_union.mp (hu.symm ▸ i.prop)).resolve_left hi⟩
  left_inv x := by
    funext i
    dsimp
    split_ifs <;> rfl
  right_inv xy := by
    apply Prod.ext
    · funext i
      dsimp
      rw [dite_eq_left i.prop]
    · funext i
      dsimp
      rw [dite_eq_right (Finset.disjoint_right.mp hd i.prop)]

@[simp] theorem split_readPattern (hd : Disjoint s t) (hu : s ∪ t = u) (ω : ι → Bool) :
    split hd hu (readPattern u ω) = (readPattern s ω, readPattern t ω) := rfl

theorem cylinder_split_symm (hd : Disjoint s t) (hu : s ∪ t = u)
    (x : Pattern s) (y : Pattern t) :
    cylinder ((split hd hu).symm (x, y)) = cylinder x ∩ cylinder y := by
  ext ω
  change readPattern u ω = (split hd hu).symm (x, y) ↔ _
  rw [Equiv.eq_symm_apply, split_readPattern, Prod.mk.injEq]
  rfl

variable (ν : ProbabilityMeasure (ι → Bool))

/-- Summation over the unobserved pattern removes its cylinder condition. -/
theorem sum_inter_cylinder (s : Finset ι) {E : Set (ι → Bool)} (hE : MeasurableSet E) :
    ∑ x : Pattern s, ν.toMeasure.real (E ∩ cylinder x) = ν.toMeasure.real E := by
  have hun : (⋃ x : Pattern s, E ∩ cylinder x) = E := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨readPattern s ω, h, rfl⟩⟩
  rw [← measureReal_iUnion_fintype _ (fun x => hE.inter (measurableSet_cylinder x)), hun]
  intro x y hxy
  exact Set.disjoint_left.mpr fun _ hx hy => hxy (Eq.trans (Eq.symm hx.2) hy.2)

/-- Amplitudes on a region and a finite part of its exterior. -/
def amplitude (s t : Finset ι) : Matrix (Pattern s) (Pattern t) ℝ :=
  Matrix.of fun x z => Real.sqrt (ν.toMeasure.real (cylinder x ∩ cylinder z))

/-- Trace out the exterior pattern in the square-root state. -/
def reduction (s t : Finset ι) : Matrix (Pattern s) (Pattern s) ℝ :=
  amplitude ν s t * (amplitude ν s t)ᴴ

theorem reduction_apply (t : Finset ι) (x y : Pattern s) :
    reduction ν s t x y = ∑ z : Pattern t,
      Real.sqrt (ν.toMeasure.real (cylinder x ∩ cylinder z)) *
      Real.sqrt (ν.toMeasure.real (cylinder y ∩ cylinder z)) := by
  simp [reduction, Matrix.mul_apply, amplitude]

theorem reduction_nonneg (t : Finset ι) (x y : Pattern s) :
    0 ≤ reduction ν s t x y := by
  rw [reduction_apply]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem reduction_posSemidef (s t : Finset ι) : (reduction ν s t).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem reduction_diag (t : Finset ι) (x : Pattern s) :
    reduction ν s t x x = ν.toMeasure.real (cylinder x) := by
  rw [reduction_apply]
  simp_rw [Real.mul_self_sqrt measureReal_nonneg]
  exact sum_inter_cylinder ν t (measurableSet_cylinder x)

theorem reduction_trace (s t : Finset ι) : (reduction ν s t).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, reduction_diag]
  simpa using sum_inter_cylinder ν s MeasurableSet.univ

end UniqueCFT.Entropy
end
