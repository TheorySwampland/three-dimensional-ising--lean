module

public import UniqueCFT.Observation.Mask
public import UniqueCFT.Observation.TilingNeighborhood
import Mathlib.Tactic.Linarith

/-! The deterministic mask of a dyadic observation. Frozen tiles are
visible from the start and the remaining tiles are revealed one at a time.
Every identity in this file holds on all half-open faces as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open Finset

/-- Regions of the physical observation grid. -/
def gridMask (N M K : ℕ) : Mask ↥(grid N K) Space where
  boundary := {x | ∃ p : ↥(grid N K), p.val ∈ frozen N M K ∧ x ∈ tile (width N p.val.1) p.val.2}
  cell p := tile (width N p.val.1) p.val.2

variable {N M K : ℕ} {x : Space} {p q : ↥(grid N K)} {S : Finset ↥(grid N K)}

theorem gridMask_cell_subset (hN : 0 < N) (M : ℕ) (p : ↥(grid N K)) :
    (gridMask N M K).cell p ⊆ cube (2 ^ K) := by
  obtain ⟨hk, hz⟩ := mem_grid.mp p.property
  exact (tile_subset_region hN hz).trans ((region_subset _).trans
    (cube_mono (pow_le_pow_right₀ (by norm_num) hk)))

theorem gridMask_cell_unique (hN : 0 < N) (hp : x ∈ (gridMask N M K).cell p)
    (hq : x ∈ (gridMask N M K).cell q) : p = q :=
  Subtype.ext ((grid_partition hN K (gridMask_cell_subset hN M p hp)).unique
    ⟨p.property, hp⟩ ⟨q.property, hq⟩)

/-- At each point the mask bit is exactly the frozen-or-revealed bit of
the unique physical tile containing that point. -/
theorem mem_gridMask_iff (hN : 0 < N) (hp : x ∈ (gridMask N M K).cell p) :
    x ∈ (gridMask N M K).region S ↔ p.val ∈ frozen N M K ∨ p ∈ S := by
  rw [Mask.mem_region]
  constructor
  · rintro (⟨q, hq, hx⟩ | ⟨q, hq, hx⟩)
    · exact Or.inl (gridMask_cell_unique hN hp (q := q) hx ▸ hq)
    · exact Or.inr (gridMask_cell_unique hN hp (q := q) hx ▸ hq)
  · rintro (hf | hs)
    · exact Or.inl ⟨p, hf, hp⟩
    · exact Or.inr ⟨p, hs, hp⟩

/-- The terminal observation is the full observation on the cube. -/
theorem gridMask_univ (hN : 0 < N) (M K : ℕ) :
    (gridMask N M K).region univ = cube (2 ^ K) := by
  ext x
  constructor
  · intro hx
    rcases ((gridMask N M K).mem_region).mp hx with ⟨p, _, hp⟩ | ⟨p, _, hp⟩ <;>
      exact gridMask_cell_subset hN M p hp
  · intro hx
    obtain ⟨p, ⟨hp, ht⟩, _⟩ := grid_partition hN K hx
    exact ((gridMask N M K).mem_region).mpr (Or.inr ⟨⟨p, hp⟩, mem_univ _, ht⟩)

/-- A nonfrozen cell is disjoint from any predecessor mask. This is the
disjointness required for the one-cell screening estimate. -/
theorem gridMask_disjoint (hN : 0 < N) (hf : p.val ∉ frozen N M K) (hs : p ∉ S) :
    Disjoint ((gridMask N M K).cell p) ((gridMask N M K).region S) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact ((mem_gridMask_iff hN hx).mp hy).elim hf hs

theorem gridMask_frozen {Ω : Type*} (L : Set Space → Ω → ℝ) (hf : p.val ∈ frozen N M K) :
    averageIncrement (L ∘ (gridMask N M K).region) p = 0 :=
  (gridMask N M K).frozen L (fun _ hx => ⟨p, hf, hx⟩)

/-- Outside the frozen strip the unaveraged change is exactly a switch
from a mask disjoint from the added tile, in every order. -/
theorem gridMask_increment {Ω : Type*} (hN : 0 < N) (hf : p.val ∉ frozen N M K)
    (L : Set Space → Ω → ℝ) (π : Priority ↥(grid N K)) :
    ∃ E : Set Space, Disjoint ((gridMask N M K).cell p) E ∧
      cellIncrement (L ∘ (gridMask N M K).region) p (π.predecessors p) =
        L (E ∪ (gridMask N M K).cell p) - L E :=
  ⟨_, gridMask_disjoint hN hf (π.notMem_predecessors p), (gridMask N M K).increment L p _⟩

/-- A width calculation for the last layer, allowing even a single core
layer. The unfrozen box contains the central cube of half the radius. -/
theorem half_radius_le (hN : 0 < N) (hM : 4 * M ≤ N) (K : ℕ) :
    (2 : ℝ) ^ K / 2 ≤ ((outer N K - 2 * M : ℕ) : ℝ) * width N K := by
  have hn : 0 < (N : ℝ) := by positivity
  cases K with
  | zero =>
    have ha : N ≤ 2 * (outer N 0 - 2 * M) := by simp [outer, inner]; omega
    have hb : (N : ℝ) ≤ 2 * ((outer N 0 - 2 * M : ℕ) : ℝ) := by exact_mod_cast ha
    simp only [width, Nat.zero_sub, pow_zero]
    field_simp
    linarith
  | succ k =>
    have ha : N ≤ outer N (k + 1) - 2 * M := by simp [outer, inner]; omega
    have hb : (N : ℝ) ≤ ((outer N (k + 1) - 2 * M : ℕ) : ℝ) := by exact_mod_cast ha
    simp only [width, Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp
    exact hb

/-- The boundary term sees the field only outside half the outer radius. -/
theorem gridMask_boundary_subset (hN : 0 < N) (hM : 4 * M ≤ N) (K : ℕ) :
    (gridMask N M K).boundary ⊆ cube (2 ^ K) \ cube (2 ^ K / 2) := by
  rintro x ⟨p, hf, hx⟩
  refine ⟨gridMask_cell_subset hN M p hx, ?_⟩
  intro hc
  obtain ⟨_, he, hn⟩ := mem_filter.mp hf
  have ht := (locate_eq_iff (width_pos hN _)).mpr hx
  rw [he] at ht
  apply hn
  rw [← ht, locate_mem_box (width_pos hN _)]
  exact cube_mono (half_radius_le hN hM K) hc

end UniqueCFT.Observation.Tiling
end
