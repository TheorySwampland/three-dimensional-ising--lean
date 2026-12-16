module

public import UniqueCFT.Entropy.Partition.Panel
import Mathlib.Tactic.Linarith

/-! A common square for each pair of blocks. Shifting this square by half
a cut width at an internal seam preserves a full gap to all earlier blocks. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition.Layout

open Finset

variable (p : Layout) {ι : Type*} [DecidableEq ι] (U : Finset ι) (pos : ι → ℂ)

noncomputable def pair (i : ℕ) : Finset ι := p.block U pos (-p.G) i ∪ p.block U pos p.w i

theorem pair_sub (i : ℕ) : p.pair U pos i ⊆ U :=
  union_subset ((p.block_sub U pos _ _).trans (p.panel_sub U pos _))
    ((p.block_sub U pos _ _).trans (p.panel_sub U pos _))

theorem pair_bounds {u : ι} {i : ℕ} (hu : u ∈ p.pair U pos i) :
    p.seam i ≤ (pos u).re ∧ (pos u).re ≤ p.seam i + p.L ∧
    -p.G ≤ (pos u).im ∧ (pos u).im ≤ -p.G + p.L := by
  rcases mem_union.mp hu with h | h <;>
    obtain ⟨hm, hl, hr⟩ := mem_filter.mp h <;>
    obtain ⟨_, ha, hb, _⟩ := mem_filter.mp (mem_sdiff.mp hm).1 <;>
    rw [p.seam_succ] at hr <;>
    exact ⟨hl, hr.le, by linarith [p.hw, p.hG], by linarith [p.hwG, p.hG, p.hGL]⟩

theorem pair_shifted {i : ℕ} (hi : i < p.n) {u : ι} (hu : u ∈ p.pair U pos i) :
    InSquare (p.shifted i) (-p.G) p.L (pos u) := by
  obtain ⟨hl, hr, hv⟩ := p.pair_bounds U pos hu
  by_cases h : i = 0
  · simpa only [InSquare, shifted, ite_eq_left h, add_zero] using And.intro hl (And.intro hr hv)
  have hj : i ∈ p.joints := mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr h, hi⟩
  have hgap : p.G / 2 ≤ |(pos u).re - p.seam i| := by
    rcases mem_union.mp hu with h₁ | h₁
    · exact p.remaining_gap U pos hj (Or.inl rfl) (mem_filter.mp h₁).1
    · exact p.remaining_gap U pos hj (Or.inr rfl) (mem_filter.mp h₁).1
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hgap
  rw [InSquare, shifted, ite_eq_right h]
  exact ⟨by linarith, by linarith [p.hG], hv⟩

theorem prior_away {i : ℕ} (hi : i < p.n) {t : ℝ} (ht : t = -p.G ∨ t = p.w)
    {u : ι} (hu : u ∈ prior (p.block U pos t) i) :
    Away (p.shifted i) (-p.G) p.L p.G (pos u) := by
  have hn : i ≠ 0 := by
    rintro rfl
    simp at hu
  have hj : i ∈ p.joints := mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, hi⟩
  obtain ⟨hm, hx⟩ := (p.prior_iff U pos t i).mp hu
  have hgap := p.remaining_gap U pos hj ht hm
  rw [abs_of_neg (sub_neg.mpr hx)] at hgap
  left
  rw [shifted, ite_eq_right hn]
  linarith

theorem previous_cost {S : Finset ι → Finset ι → ℝ} {C : ℝ}
    (h : p.Costs U S pos C) {i : ℕ} (hi : i < p.n) :
    Budget U S (p.pair U pos i)
      (prior (p.block U pos (-p.G)) i ∪ prior (p.block U pos p.w) i)
      (C * (1 + p.L / p.G)) := by
  have hs (t : ℝ) : prior (p.block U pos t) i ⊆ U :=
    prior_subset fun _ _ => (p.block_sub U pos t _).trans (p.panel_sub U pos t)
  apply (h.previous i (mem_range.mpr hi)).budget (p.pair_sub U pos i)
    (union_subset (hs _) (hs _)) p.hG
    (fun _ hu => p.pair_shifted U pos hi hu)
  intro u hu
  rcases mem_union.mp hu with h₁ | h₁
  · exact p.prior_away U pos hi (Or.inl rfl) h₁
  · exact p.prior_away U pos hi (Or.inr rfl) h₁

end UniqueCFT.Entropy.Partition.Layout
