module

public import UniqueCFT.Observation.TilingGeometry
import Mathlib.Algebra.BigOperators.Fin

/-! The full finite grid and its exact decomposition into core and annuli. -/

@[expose] public section
namespace UniqueCFT.Observation.Tiling

open Finset

/-- A grid position includes the layer index because different scales reuse
the same integer coordinates. -/
abbrev Position := ℕ × Index

/-- Cells in the core and K successive outer annuli. -/
def grid (N K : ℕ) : Finset Position :=
  (range (K + 1)).biUnion fun k => (layer N k).image (Prod.mk k)

theorem mem_grid {N K : ℕ} {p : Position} :
    p ∈ grid N K ↔ p.1 ≤ K ∧ p.2 ∈ layer N p.1 := by
  rcases p with ⟨k, z⟩
  simp [grid, Nat.lt_succ_iff, and_assoc, and_left_comm, and_comm]

/-- Sum over all cells in their physical order of grouping, irrespective of
the separate enumeration used to reveal their contents. -/
theorem grid_sum {A : Type*} [AddCommMonoid A] (N K : ℕ) (f : Position → A) :
    ∑ p ∈ grid N K, f p = ∑ z ∈ layer N 0, f (0, z) +
      ∑ i : Fin K, ∑ z ∈ layer N (i.val + 1), f (i.val + 1, z) := by
  have h : Set.PairwiseDisjoint (↑(range (K + 1)))
      (fun k => (layer N k).image (Prod.mk k)) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    obtain ⟨w, _, hw⟩ := mem_image.mp hq
    exact hne (congrArg Prod.fst hw.symm)
  rw [grid, sum_biUnion h, sum_range_succ', add_comm, sum_range]
  have he (k : ℕ) : ∑ p ∈ (layer N k).image (Prod.mk k), f p =
      ∑ z ∈ layer N k, f (k, z) := sum_image (fun _ _ _ _ e => congrArg Prod.snd e)
  simp only [he]

/-- Exact cardinality of the entire dyadic observation grid. -/
theorem card_grid (N K : ℕ) : #(grid N K) = 8 * N ^ 3 + K * (56 * N ^ 3) := by
  simpa only [sum_const, smul_eq_mul, mul_one, card_layer_zero, card_layer_succ, card_univ,
    Fintype.card_fin] using grid_sum N K (fun _ => (1 : ℕ))

/-- The grid tiles the observation cube, including points on interfaces. -/
theorem grid_partition {x : Space} {N : ℕ} (hN : 0 < N) (K : ℕ) (hx : x ∈ cube (2 ^ K)) :
    ∃! p : Position, p ∈ grid N K ∧ x ∈ tile (width N p.1) p.2 := by
  simp only [mem_grid, and_assoc]
  exact existsUnique_tile hN K hx

end UniqueCFT.Observation.Tiling
