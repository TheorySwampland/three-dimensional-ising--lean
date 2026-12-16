module

public import UniqueCFT.Lattice.GermJoin.Cover
public import UniqueCFT.Lattice.Planar.Cover
public import UniqueCFT.Entropy.Contact.SeamCover
import Mathlib.Tactic.Linarith

/-! Fit admissible buffered updates around an inward displacement of
each grid square. The windows still lie in the original squares and
different windows remain separated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Metric Filter Set Narrow Narrow.Germ QFTModel.Ising3D

variable {l η : ℝ}

/-- The half margin is reserved for the reference window. -/
theorem Patch.covers_tile (hη : 0 < η) (hs : η < l / 2) (i : PlaneSite) :
    ∃ p : Patch, tile l η i ⊆ p.core ∧ closure p.window ⊆ tile l (η / 2) i := by
  let A := {x : ℂ | dist (lift x) (lift (center l i)) < l / 2 - η / 2}
  have ho : IsOpen A := by
    have hc : Continuous lift := (LipschitzWith.of_dist_le_mul
      (K := 1) (fun x y => by simpa using lift_distance x y)).continuous
    exact isOpen_lt (hc.dist continuous_const) continuous_const
  have ha : A.Nonempty := ⟨center l i, by
    change dist _ _ < _
    rw [dist_self]
    linarith⟩
  have ht : tile l η i ⊆ A := fun x hx =>
    (mem_tile.mp hx).trans_lt (show l / 2 - η < l / 2 - η / 2 by linarith)
  obtain ⟨p, hp, hp'⟩ := Patch.covers_compact ho ha ht (tile_compact _ _ _)
  exact ⟨p, hp', hp.trans (fun _ h => mem_tile.mpr (le_of_lt h))⟩

theorem Patch.separated_tiles (hl : 0 < l) (hη : 0 < η)
    {P : PlaneSite → Patch} (h : ∀ j, closure (P j).window ⊆ tile l (η/2) j)
    {i j : PlaneSite} (hij : i ≠ j) : Disjoint (P i).window (P j).core := by
  apply disjoint_left.mpr
  intro x hx hy
  have he := tile_separation hl hij (h i (subset_closure hx))
    (h j (subset_closure ((P j).inside hy)))
  rw [dist_self] at he
  linarith

namespace Records

variable {μ : FieldLaw} (D : Records μ) {i : Patch} {c : ℂ} {r : ℝ} {S : Set Patch}
    {K : Set ℂ}

/-- The compact subset may be empty. No lower bound on the radius of
the original cover is assumed. -/
theorem fine_grid_of_cut {Γ : Set ℂ} (hf : D.system.Fine (i.core \ Γ) S)
    (hk : IsCompact K) (hi : K ⊆ i.core \ Γ) :
    ∃ l : ℝ, ∃ hl : 0 < l, ∀ j ∈ cells hk.isBounded hl,
      ∀ p : Patch, closure p.window ⊆ tile l 0 j → p ∈ D.system.cuts i S := by
  let Q (V : Set ℂ) := ∀ p : Patch, closure p.window ⊆ V → p ∈ S
  obtain ⟨l, hl, _, hh, hv⟩ := exists_inner_tiles (U := i.core) (P := Q) hk (by
    intro x hx
    obtain ⟨d, hd, ha⟩ := hf x (hi hx)
    obtain ⟨e, he, hsub⟩ := isOpen_iff.mp i.open_core x (hi hx).1
    exact ⟨min d e, lt_min hd he, (ball_subset_ball (min_le_right _ _)).trans hsub,
      fun p hp => ha p (hp.trans (ball_subset_ball (min_le_left _ _)))⟩)
  refine ⟨l, hl, ?_⟩
  intro j hj p hp
  obtain ⟨V, ht, hQ⟩ := hv j hj
  refine ⟨hQ _ (hp.trans ht), ?_⟩
  intro x hx
  exact hh (mem_iUnion₂.mpr ⟨j, hj, hp (subset_closure hx)⟩)

theorem fine_grid (hf : D.system.Fine (i.core \ sphere c r) S)
    (hk : IsCompact K) (hi : K ⊆ i.core \ sphere c r) :
    ∃ l : ℝ, ∃ hl : 0 < l, ∀ j ∈ cells hk.isBounded hl,
      ∀ p : Patch, closure p.window ⊆ tile l 0 j → p ∈ D.system.cuts i S :=
  D.fine_grid_of_cut hf hk hi

end Records
end UniqueCFT.Entropy.Planar
end
