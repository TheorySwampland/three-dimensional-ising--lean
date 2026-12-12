module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Osterwalder–Schrader axioms

The Euclidean Schwinger family `S = (S n)` and the scalar OS axioms E0–E4 used by
the models on Euclidean space. Spatial dimension is `d > 0`; Euclidean
spacetime has dimension `d + 1`, with coordinate `0` as Euclidean time.

Based on OS I (1973), §§2–3, especially the compact-test cluster formulation (3.1).
Local changes include vacuum normalization and explicit existence of the admissible
reflected and translated products used by E2 and E4.
-/

/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Adapted from xiyin137/OSreconstruction at cf0904e34a7c146a9f312f601e3707dca4a87697,
`os-reconstruction/verification/comparator/Definitions.lean`.
-/

@[expose] public section

noncomputable section
namespace ConstructiveQFT.OsterwalderSchraderAxiom

open scoped SchwartzMap

/-- A Euclidean spacetime point with time indexed by 0 and d spatial coordinates. -/
abbrev Point (d : ℕ) : Type := Fin (d + 1) → ℝ
/-- The ordered configuration of n labelled insertion points. -/
abbrev Config (d n : ℕ) : Type := Fin n → Point d
/-- Complex Schwartz functions of all n insertion points. -/
abbrev Test (d n : ℕ) : Type := SchwartzMap (Config d n) ℂ

/-- A finitely supported sequence of Schwartz tests. -/
structure Borchers (d : ℕ) where
  /-- Test function at each particle number. -/
  funcs : (n : ℕ) → Test d n
  /-- Largest degree allowed to have a nonzero component. -/
  bound : ℕ
  bound_spec : ∀ n, bound < n → funcs n = 0

/-- Coincident configurations, including every pair of distinct labels. -/
def coincidenceLocus (d n : ℕ) : Set (Config d n) :=
  {x | ∃ i j : Fin n, i ≠ j ∧ x i = x j}

/-- All derivatives vanish on every coincidence diagonal. -/
def VanishesOnDiagonal {d n : ℕ} (f : Test d n) : Prop :=
  ∀ k : ℕ, ∀ x : Config d n, x ∈ coincidenceLocus d n →
    iteratedFDeriv ℝ k (f : Config d n → ℂ) x = 0

/-- Complex subspace of Schwartz functions flat on the coincidence locus. -/
def zeroDiagonalSubmodule (d n : ℕ) : Submodule ℂ (Test d n) where
  carrier := {f | VanishesOnDiagonal f}
  zero_mem' := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk
      ext m
      simp
    · change iteratedFDeriv ℝ k (fun _ : Config d n => (0 : ℂ)) x = 0
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hk (0 : ℂ)) x
  add_mem' := by
    intro f g hf hg k x hx
    change iteratedFDeriv ℝ k
      ((f : Config d n → ℂ) + (g : Config d n → ℂ)) x = 0
    exact (iteratedFDeriv_add_apply
      ((f : Test d n).smooth _).contDiffAt
      ((g : Test d n).smooth _).contDiffAt).trans
      (by rw [hf k x hx, hg k x hx, zero_add])
  smul_mem' := by
    intro c f hf k x hx
    change iteratedFDeriv ℝ k (c • (f : Config d n → ℂ)) x = 0
    exact (iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c)
      (((f : Test d n).smooth _).contDiffAt)).trans
      (by rw [hf k x hx, smul_zero])

/-- The OS-I test space °S, with the subspace topology and linear operations. -/
def ZeroTest (d n : ℕ) : Type := ↥(zeroDiagonalSubmodule d n)
instance (d n : ℕ) : AddCommMonoid (ZeroTest d n) := by
  delta ZeroTest; infer_instance
instance (d n : ℕ) : Module ℂ (ZeroTest d n) := by
  delta ZeroTest; infer_instance
instance (d n : ℕ) : TopologicalSpace (ZeroTest d n) := by
  delta ZeroTest; infer_instance

/-- Euclidean n-point functionals on tests flat at coincidences, at every arity. -/
abbrev SchwingerFamily (d : ℕ) : Type := (n : ℕ) → ZeroTest d n → ℂ

/-- Reflect a spacetime point across the time-zero hyperplane. -/
def timeReflection (d : ℕ) (x : Point d) : Point d :=
  fun i => if i = 0 then -x 0 else x i

/-- Simultaneous time reflection of all insertion points. -/
def timeReflectionN (d : ℕ) {n : ℕ} (x : Config d n) : Config d n :=
  fun i => timeReflection d (x i)

/-- Configurations with strictly ordered, strictly positive time coordinates. -/
def orderedPositiveTimeRegion (d n : ℕ) : Set (Config d n) :=
  {x | ∀ i : Fin n, 0 < x i 0 ∧ ∀ j : Fin n, i < j → x i 0 < x j 0}

/-- The positive-time test space of OS I §2. Every derivative, including order zero,
vanishes outside the open ordered-time region. The closed support may meet its boundary. -/
def IsPositiveTimeTest {d n : ℕ} (f : Test d n) : Prop :=
  ∀ (k : ℕ) (x : Config d n), x ∉ orderedPositiveTimeRegion d n →
    iteratedFDeriv ℝ k (f : Config d n → ℂ) x = 0

/-- The tensor used in the OS sum, specified by its pointwise values. -/
def OSTensorRelation {d n m : ℕ} (f : Test d n) (g : Test d m)
    (h : Test d (n + m)) : Prop :=
  ∀ x, h x = starRingEnd ℂ
    (f (fun i => timeReflection d (x (Fin.castAdd m i)))) *
    g (fun j => x (Fin.natAdd n j))

/-- The finite OS sum for an explicit family of reflected tensor witnesses. -/
def osInnerProduct {d : ℕ} (S : SchwingerFamily d) (F G : Borchers d)
    (H : (n m : ℕ) → ZeroTest d (n + m)) : ℂ :=
  ∑ n ∈ Finset.range (F.bound + 1),
    ∑ m ∈ Finset.range (G.bound + 1), S (n + m) (H n m)

/-- Normalized OS-I Euclidean Schwinger distributions. E0 acts on °S with its
subspace topology. E1 uses proper rotations. E3 makes reversing the reflected
labels in E0/E2 equivalent to leaving their order unchanged. -/
structure OsterwalderSchraderFamily (d : ℕ) [NeZero d] where
  /-- The joint Schwinger distributions in all orders. -/
  S : SchwingerFamily d
  /-- S₀ = 1 as a distribution on the one-point zero-fold product. -/
  normalized : ∀ f : ZeroTest d 0, S 0 f = f.val 0
  E0_tempered : ∀ n, Continuous (S n)
  E0_linear : ∀ n, IsLinearMap ℂ (S n)
  E0_reality : ∀ (n : ℕ) (f g : ZeroTest d n),
    (∀ x, g.1 x = starRingEnd ℂ (f.1 (timeReflectionN d x))) →
    starRingEnd ℂ (S n f) = S n g
  E1_translation_invariant : ∀ (n : ℕ) (a : Point d) (f g : ZeroTest d n),
    (∀ x, g.1 x = f.1 (fun i => x i + a)) → S n f = S n g
  E1_rotation_invariant : ∀ (n : ℕ) (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
    R.transpose * R = 1 → R.det = 1 → ∀ (f g : ZeroTest d n),
    (∀ x, g.1 x = f.1 (fun i => R.mulVec (x i))) → S n f = S n g
  E2_reflection_positive : ∀ (F : Borchers d),
    (∀ n, IsPositiveTimeTest (F.funcs n)) →
    ∃ H : (n m : ℕ) → ZeroTest d (n + m),
      (∀ n m, OSTensorRelation (F.funcs n) (F.funcs m) (H n m).val) ∧
      let form := osInnerProduct S F F H
      form.im = 0 ∧ 0 ≤ form.re
  E3_symmetric : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f g : ZeroTest d n),
    (∀ x, g.1 x = f.1 (fun i => x (σ i))) → S n f = S n g
  /-- Compact-test clustering, uniformly in large spatial translations. The tensor
  lies in °S after separation. Proper rotation invariance gives the fixed Euclidean
  ray condition of OS I (3.1) by rotating that ray into a spatial direction. -/
  E4_cluster : ∀ (n m : ℕ) (f : ZeroTest d n) (g : ZeroTest d m),
    HasCompactSupport (f.val : Config d n → ℂ) →
    HasCompactSupport (g.val : Config d m → ℂ) →
    ∀ ε : ℝ, ε > 0 → ∃ R : ℝ, R > 0 ∧
      ∀ a : Point d, a 0 = 0 → (∑ i : Fin d, (a (Fin.succ i)) ^ 2) > R ^ 2 →
        ∃ h : ZeroTest d (n + m),
          (∀ x, h.val x = f.val (fun i => x (Fin.castAdd m i)) *
            g.val (fun j => x (Fin.natAdd n j) - a)) ∧
          ‖S (n + m) h - S n f * S m g‖ < ε

end ConstructiveQFT.OsterwalderSchraderAxiom
end
