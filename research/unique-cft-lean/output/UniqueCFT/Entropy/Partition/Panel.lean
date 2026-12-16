module

public import UniqueCFT.Entropy.Partition.Cost
import Mathlib.Tactic.Linarith

/-! The two endpoint guards protect the corners as well as the straight
edges of a through-cut. The proof works pointwise, including at all sites
exactly on an internal or external seam. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition.Layout

open Finset

variable (p : Layout) {ι : Type*} [DecidableEq ι] (U : Finset ι) (pos : ι → ℂ)
    {S : Finset ι → Finset ι → ℝ} {C : ℝ}

theorem guard_cost (h : p.Costs U S pos C) {t u : ℝ} (ht : t ∈ ({-p.G, p.w} : Finset ℝ))
    (hsep : t + p.G + p.w ≤ u ∨ u + p.G + p.w ≤ t) (j : ℕ) (hj : j ∈ p.joints) :
    Budget U S (p.guard U pos t j) (p.panel U pos u) (C * (1 + (p.G + 2 * p.d) / p.d)) := by
  apply (h.guard t ht j hj).budget (p.guard_sub U pos t j) (p.panel_sub U pos u) p.hd
  · intro i hi
    obtain ⟨_, hx, hy, hz⟩ := mem_filter.mp hi
    obtain ⟨ha, hb⟩ := abs_lt.mp hx
    exact ⟨by linarith, by linarith, hy.le, by linarith⟩
  · intro i hi
    obtain ⟨_, ha, hb, _⟩ := mem_filter.mp hi
    refine Or.inr (Or.inr ?_)
    rcases hsep with hs | hs
    · exact Or.inr (by linarith [p.hdw, p.hd])
    · exact Or.inl (by linarith [p.hdw, p.hd])

/-- Every point of the expanded cut is either still in the panel or
already included in the guard. No part of the environment can remain. -/
theorem cut_cost (h : p.Costs U S pos C) {t : ℝ} (ht : t ∈ ({-p.G, p.w} : Finset ℝ))
    (j : ℕ) (hj : j ∈ p.joints) :
    Budget U S (p.cut U pos t j) (U \ (p.guard U pos t j ∪ p.panel U pos t))
      (C * (1 + p.G / p.d)) := by
  apply (h.cut t ht j hj).budget ((p.cut_sub U pos t j).trans (p.panel_sub U pos t))
    sdiff_subset p.hd
  · intro i hi
    obtain ⟨hm, hx⟩ := mem_filter.mp hi
    obtain ⟨_, ha, hb, _⟩ := mem_filter.mp hm
    obtain ⟨hl, hr⟩ := abs_lt.mp hx
    exact ⟨by linarith, by linarith, ha.le, hb.le⟩
  · intro i hi
    obtain ⟨hU, hn⟩ := mem_sdiff.mp hi
    unfold Away
    by_contra! hx
    have hp : i ∉ p.panel U pos t := fun h' => hn (mem_union_right _ h')
    apply hn
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hU, hp⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
      hx.2.2.1, hx.2.2.2⟩

theorem guarded (h : p.Costs U S pos C) {t u : ℝ} (ht : t ∈ ({-p.G, p.w} : Finset ℝ))
    (hsep : t + p.G + p.w ≤ u ∨ u + p.G + p.w ≤ t) :
    Guarded U S (p.panel U pos t) (p.panel U pos u) p.joints
      (p.guard U pos t) (p.cut U pos t)
      (C * (1 + (p.G + 2 * p.d) / p.d)) (C * (1 + p.G / p.d)) where
  guard_sub j _ := p.guard_sub U pos t j
  guard_disjoint _ _ := disjoint_sdiff_self_left.mono_left (filter_subset _ _)
  guard_cost j hj := p.guard_cost U pos h ht hsep j hj
  cut_sub j _ := p.cut_sub U pos t j
  cut_cost j hj := p.cut_cost U pos h ht j hj

/-- The first i blocks include exactly the remaining sites strictly to the
left of seam i. -/
theorem prior_iff {u : ι} (t : ℝ) (i : ℕ) :
    u ∈ prior (p.block U pos t) i ↔
      u ∈ p.panel U pos t \ p.pins U pos ∧ (pos u).re < p.seam i := by
  induction i with
  | zero =>
    rw [prior_zero, seam_zero]
    refine ⟨fun h => (notMem_empty _ h).elim, ?_⟩
    rintro ⟨h, h'⟩
    exact (lt_asymm (mem_filter.mp (mem_sdiff.mp h).1).2.2.2.1 h').elim
  | succ i ih =>
    rw [prior_succ, mem_union, ih]
    have hs := p.seam_mono (Nat.le_succ i)
    unfold block
    rw [mem_filter]
    grind

theorem block_cover (t : ℝ) :
    prior (p.block U pos t) p.n = p.panel U pos t \ p.pins U pos := by
  ext u
  rw [p.prior_iff U pos]
  exact and_iff_left_of_imp fun h => (mem_filter.mp (mem_sdiff.mp h).1).2.2.2.2

theorem cut_mem_pins {j : ℕ} (hj : j ∈ p.joints) {t : ℝ} (ht : t = -p.G ∨ t = p.w) :
    p.cut U pos t j ⊆ p.pins U pos := by
  rcases ht with rfl | rfl
  · exact (subset_biUnion_of_mem _ hj).trans (subset_union_right.trans subset_union_left)
  · exact (subset_biUnion_of_mem _ hj).trans subset_union_right

/-- Any remaining site is at least half the cut width from every seam. -/
theorem remaining_gap {j : ℕ} (hj : j ∈ p.joints) {t : ℝ} (ht : t = -p.G ∨ t = p.w)
    {u : ι} (hu : u ∈ p.panel U pos t \ p.pins U pos) :
    p.G / 2 ≤ |(pos u).re - p.seam j| := by
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hu
  exact le_of_not_gt fun h => hn (p.cut_mem_pins U pos hj ht (mem_filter.mpr ⟨hp, h⟩))

end UniqueCFT.Entropy.Partition.Layout
