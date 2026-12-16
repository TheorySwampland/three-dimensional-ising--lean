module

public import UniqueCFT.Lattice.Collision.Transfer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isolated pairs in arbitrary finite domains

The finite-volume derivative of the pair need not be antisymmetric.
Use its antisymmetric part as the reference. Reflection about the lattice
midpoint interchanges the two predictions at the outer boundary with a
minus sign. Their centered gaps give the desired estimate without any
error from the boundary of the ambient domain.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit Mixing Contact

/-- One centered difference, before division by its physical step. -/
def step (D : Finset Site) (x e : Site) (σ : ↥D → Bool) : ℝ :=
  spinAt D (x + e) σ - spinAt D (x - e) σ

/-- A skew reference derivative for the physical pair. -/
def reference (D : Finset Site) (x y e : Site) : ℝ :=
  (expectation D (pairStep D x y e) - expectation D (pairStep D y x e)) / 2

/-- The two-spin term remaining after the velocity cancellation. -/
def centered (D : Finset Site) (x y e : Site) (σ : ↥D → Bool) : ℝ :=
  pairStep D x y e σ - reference D x y e

/-- Two disjoint small cubes in a common cube centered at the midpoint. -/
structure PairBox (x y o : Site) (t r : ℕ) : Prop where
  midpoint : x + y = 2 • o
  large : 4 ≤ t
  apart : 2 * t ≤ latticeRadius (y - x)
  left : latticeRadius (x - o) + t ≤ r
  right : latticeRadius (y - o) + t ≤ r

variable {ν : CriticalState} {D : Finset Site} {x y o e : Site} {t r R : ℕ}

theorem PairBox.symm (h : PairBox x y o t r) : PairBox y x o t r :=
  ⟨(add_comm y x).trans h.midpoint, h.large, by rw [radius_symm]; exact h.apart,
    h.right, h.left⟩

theorem PairBox.mono (h : PairBox x y o t r) (hr : r ≤ R) : PairBox x y o t R :=
  ⟨h.midpoint, h.large, h.apart, h.left.trans hr, h.right.trans hr⟩

theorem cube_subset (hx : latticeRadius (x - o) + t ≤ r) :
    translate x (box t) ⊆ translate o (box r) := by
  intro a ha
  have h₁ := mem_cube.mp ha
  have h₂ := radius_triangle a x o
  exact mem_cube.mpr (by omega)

theorem spin_local (D : Finset Site) (hx : latticeRadius (x - o) ≤ r) :
    SpinLocal (inside D o r) (spinAt D x) := by
  intro σ τ h
  by_cases hi : x ∈ D
  · rw [spinAt_mem hi, spinAt_mem hi, h _ (mem_inside.mpr hx)]
  · simp [spinAt, hi]

theorem offsets (ht : 4 ≤ t) (he : latticeRadius e ≤ 2) (x : Site) :
    latticeRadius (x + e - x) ≤ t ∧ latticeRadius (x - e - x) ≤ t := by
  have h₁ : latticeRadius (x + e - x) ≤ 2 := by rwa [offset_radius]
  have h₂ : latticeRadius (x - e - x) ≤ 2 := by
    rw [show x - e - x = -(x + e - x) by abel]
    simpa [latticeRadius] using h₁
  exact ⟨h₁.trans (by omega), h₂.trans (by omega)⟩

theorem step_local (D : Finset Site) (x : Site) (ht : 4 ≤ t) (he : latticeRadius e ≤ 2) :
    SpinLocal (inside D x t) (step D x e) := by
  intro σ τ h
  exact congrArg₂ (· - ·) (spin_local D (offsets ht he x).1 σ τ h)
    (spin_local D (offsets ht he x).2 σ τ h)

theorem PairBox.offset_inside (h : PairBox x y o t r) (he : latticeRadius e ≤ 2) :
    latticeRadius (x + e - o) ≤ r ∧ latticeRadius (x - e - o) ≤ r :=
  ⟨mem_cube.mp (cube_subset h.left (mem_cube.mpr (offsets h.large he x).1)),
    mem_cube.mp (cube_subset h.left (mem_cube.mpr (offsets h.large he x).2))⟩

theorem PairBox.pair_local (h : PairBox x y o t r) (D : Finset Site) (he : latticeRadius e ≤ 2) :
    SpinLocal (inside D o r) (pairStep D x y e) :=
  pairStep_local D (h.offset_inside he).1 (h.offset_inside he).2
    ((Nat.le_add_right _ _).trans h.right)

theorem spin_flip (D : Finset Site) (x : Site) (σ : ↥D → Bool) :
    spinAt D x (fun v => !σ v) = -spinAt D x σ := by
  by_cases h : x ∈ D
  · rw [spinAt_mem h, spinAt_mem h]
    cases σ ⟨x, h⟩ <;> simp [DSS.sgn]
  · simp [spinAt, h]

theorem pair_even (D : Finset Site) (x y e : Site) (σ : ↥D → Bool) :
    pairStep D x y e (fun v => !σ v) = pairStep D x y e σ := by
  simp only [pairStep, spin_flip]
  ring

theorem reference_skew (D : Finset Site) (x y e : Site) :
    reference D x y e = -reference D y x e := by unfold reference; ring

namespace Transfer

variable (u : Transfer ν)

/-- Initial cost on the two small separated cubes. -/
def pairCost (t : ℕ) : ℝ := u.A ^ 2 * density ν t / t

theorem initial_pair (h : PairBox x y o t r) (hT : translate o (box r) ⊆ D)
    (he : latticeRadius e ≤ 2) (σ : ↥D → Bool) :
    |predict D o r (pairStep D x y e) σ| ≤ u.pairCost t := by
  have ht : 0 < t := lt_of_lt_of_le (by decide : 0 < 4) h.large
  have hsep : t + t ≤ latticeRadius (y - x) := by rw [← two_mul]; exact h.apart
  have hy : latticeRadius (y - y) ≤ t := by simp [latticeRadius]
  refine (predict_pair_le (step_local D x h.large he) (spin_local D hy)
    (separated_of_dist _ hsep) (surface_outside D h.left) (surface_outside D h.right)
    (u.step ((cube_subset h.left).trans hT) h.large he)
    (u.center ((cube_subset h.right).trans hT) ht) σ).trans_eq ?_
  unfold pairCost
  rw [div_mul_eq_mul_div, ← sq, mul_pow, Real.sq_sqrt (density_pos ν ht).le]

theorem reference_le (h : PairBox x y o t r) (hT : translate o (box r) ⊆ D)
    (he : latticeRadius e ≤ 2) : |reference D x y e| ≤ u.pairCost t := by
  have hx := average_bounded (coupling (graph D)) 0 (u.initial_pair h hT he)
  have hy := average_bounded (coupling (graph D)) 0 (u.initial_pair h.symm hT he)
  unfold predict at hx hy
  rw [average_project] at hx hy
  unfold reference expectation
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hx).1, (abs_le.mp hx).2,
    (abs_le.mp hy).1, (abs_le.mp hy).2]

theorem pair_gap (h : PairBox x y o t r) (hT : translate o (box r) ⊆ D)
    (he : latticeRadius e ≤ 2) (hR : u.b * r ≤ R) (σ : ↥D → Bool) :
    |predict D o R (pairStep D x y e) σ - expectation D (pairStep D x y e)| ≤
      u.C * (density ν R / density ν r) * u.pairCost t :=
  u.even (by have := h.large; have := h.left; omega) hR (h.pair_local D he)
    (pair_even D x y e) (u.initial_pair h hT he) σ

/-- Uniform conditional two-spin estimate with the skew counterterm. -/
theorem centered_pair (h : PairBox x y o t r) (hT : translate o (box R) ⊆ D)
    (he : latticeRadius e ≤ 2) (hR : u.b * r ≤ R) (σ : ↥D → Bool) :
    |predict D o R (centered D x y e) σ| ≤
      u.C * (density ν R / density ν r) * u.pairCost t := by
  have hrR := (Nat.le_mul_of_pos_left r (by have := u.large; omega : 0 < u.b)).trans hR
  have h₀ : translate o (box r) ⊆ D := by
    apply Finset.Subset.trans _ hT
    intro a ha
    exact mem_cube.mpr ((mem_cube.mp ha).trans hrR)
  have hx := u.pair_gap h h₀ he hR σ
  have hy := u.pair_gap h.symm h₀ he hR (σ ∘ reflect hT)
  have hoff := (h.mono hrR).offset_inside he
  have heq := project_pairStep_reflect hT h.midpoint hoff.1 hoff.2 σ
  change predict D o R (pairStep D x y e) σ =
    -predict D o R (pairStep D y x e) (σ ∘ reflect hT) at heq
  unfold centered
  rw [predict_sub, predict_const, reference]
  apply abs_le.mpr
  constructor <;> linarith only [heq, (abs_le.mp hx).1, (abs_le.mp hx).2,
    (abs_le.mp hy).1, (abs_le.mp hy).2]

end Transfer
end UniqueCFT.Lattice.Collision
end
