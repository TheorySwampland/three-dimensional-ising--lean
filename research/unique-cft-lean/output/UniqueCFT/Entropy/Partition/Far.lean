module

public import UniqueCFT.Entropy.Partition.Previous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Once the comparison rectangles have absorbed all adjacent records,
the unmeasured block lies a macroscopic distance from every other record. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition.Layout

open Finset

variable (p : Layout) {ι : Type*} [DecidableEq ι] (U : Finset ι) (pos : ι → ℂ)

private theorem record_location {u : ι} {t : ℝ} {j : ℕ}
    (hu : u ∈ p.guard U pos t j ∨ u ∈ p.cut U pos t j) :
    u ∈ U ∧ |(pos u).re - p.seam j| < p.G / 2 + p.d ∧
      t - p.d < (pos u).im ∧ (pos u).im < t + p.G + p.d := by
  rcases hu with hg | hc
  · exact ⟨p.guard_sub U pos t j hg, (mem_filter.mp hg).2⟩
  · obtain ⟨hm, hx⟩ := mem_filter.mp hc
    obtain ⟨hU, hl, hr, _⟩ := mem_filter.mp hm
    have := p.hd
    exact ⟨hU, by linarith, by linarith, by linarith⟩

theorem pin_location {u : ι} (hu : u ∈ p.pins U pos) :
    ∃ j ∈ p.joints, ∃ t : ℝ, (t = -p.G ∨ t = p.w) ∧
      u ∈ U ∧ |(pos u).re - p.seam j| < p.G / 2 + p.d ∧
      t - p.d < (pos u).im ∧ (pos u).im < t + p.G + p.d := by
  simp only [pins, records, mem_union, mem_biUnion] at hu
  rcases hu with (((⟨j, hj, h⟩ | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨j, hj, h⟩)
  · exact ⟨j, hj, _, Or.inl rfl, p.record_location U pos (Or.inl h)⟩
  · exact ⟨j, hj, _, Or.inr rfl, p.record_location U pos (Or.inl h)⟩
  · exact ⟨j, hj, _, Or.inl rfl, p.record_location U pos (Or.inr h)⟩
  · exact ⟨j, hj, _, Or.inr rfl, p.record_location U pos (Or.inr h)⟩

theorem pins_sub : p.pins U pos ⊆ U := by
  intro i hi
  obtain ⟨_, _, _, _, hU, _⟩ := p.pin_location U pos hi
  exact hU

theorem far_away {i : ℕ} {u : ι}
    (hu : u ∈ p.pins U pos \ (p.enlarged U pos (-p.G) i ∪ p.enlarged U pos p.w i)) :
    Away (p.seam i) (-p.G) p.L (p.L / 2) (pos u) := by
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hu
  obtain ⟨j, _, t, ht, hU, hx, hy⟩ := p.pin_location U pos hp
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  by_cases h : j < i
  · have hs := p.seam_mono (show j + 1 ≤ i from h)
    rw [p.seam_succ] at hs
    left
    linarith [p.hGL, p.hG, p.hdG]
  by_cases h' : i + 1 < j
  · have hs := p.seam_mono (show i + 1 + 1 ≤ j from h')
    rw [p.seam_succ, p.seam_succ] at hs
    right
    left
    linarith [p.hGL, p.hG, p.hdG]
  have he : u ∈ p.enlarged U pos t i :=
    mem_filter.mpr ⟨hU, by linarith [p.seam_mono (not_lt.mp h)],
      by linarith [p.seam_mono (not_lt.mp h')], hy⟩
  apply False.elim
  apply hn
  rcases ht with rfl | rfl
  · exact mem_union_left _ he
  · exact mem_union_right _ he

theorem far_cost {S : Finset ι → Finset ι → ℝ} {C : ℝ}
    (h : p.Costs U S pos C) (i : ℕ) (hi : i < p.n) :
    Budget U S (p.pair U pos i) (p.pins U pos \
      (p.enlarged U pos (-p.G) i ∪ p.enlarged U pos p.w i)) (3 * C) := by
  have he : C * (1 + p.L / (p.L / 2)) = 3 * C := by
    have := p.hL
    field_simp
    ring
  rw [← he]
  exact (h.far i (mem_range.mpr hi)).budget (p.pair_sub U pos i)
    (sdiff_subset.trans (p.pins_sub U pos)) (half_pos p.hL) (fun _ hu => p.pair_bounds U pos hu)
    (fun _ hu => p.far_away U pos hu)

end UniqueCFT.Entropy.Partition.Layout
