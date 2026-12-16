module

public import UniqueCFT.Entropy.Partition.Square
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! Sites of paired strips, guards, cuts and enlarged blocks in an
arbitrary observation frame. The outer rectangles are open. Internal
blocks assign their left edge to themselves and their right edge to the
next block. All definitions apply even to sites on these edges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Partition

open Finset

/-- n periods of length L, depth G, gap w and guard thickness d. -/
structure Layout where
  n : ℕ
  L : ℝ
  G : ℝ
  w : ℝ
  d : ℝ
  hd : 0 < d
  hdw : 8 * d ≤ w
  hwG : w ≤ G
  hGL : 8 * G ≤ L

namespace Layout

variable (p : Layout)

theorem hw : 0 < p.w := by linarith [p.hd, p.hdw]
theorem hG : 0 < p.G := p.hw.trans_le p.hwG
theorem hL : 0 < p.L := by linarith [p.hG, p.hGL]
theorem hdG : p.d ≤ p.G := by linarith [p.hd, p.hdw, p.hwG]

/-- Horizontal coordinate of a seam. Only strict internal seams are cut. -/
def seam (i : ℕ) : ℝ := i * p.L
def joints : Finset ℕ := Ico 1 p.n

@[simp] theorem seam_zero : p.seam 0 = 0 := by simp [seam]

theorem seam_succ (i : ℕ) : p.seam (i + 1) = p.seam i + p.L := by
  simp [seam, add_mul]

theorem seam_mono : Monotone p.seam := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) p.hL.le

theorem joints_count : p.joints.card ≤ p.n := by simp [joints]

/-- The horizontal position of the square charged for earlier blocks. -/
noncomputable def shifted (i : ℕ) : ℝ := p.seam i + if i = 0 then 0 else p.G / 2

variable {ι : Type*} [DecidableEq ι] (U : Finset ι) (pos : ι → ℂ)

/-- One full rectangular wing, specified by its lower vertical coordinate. -/
def panel (t : ℝ) : Finset ι :=
  U.filter fun u => t < (pos u).im ∧ (pos u).im < t + p.G ∧
    0 < (pos u).re ∧ (pos u).re < p.seam p.n

/-- A through-cut has the full depth of its panel and width G. -/
def cut (t : ℝ) (j : ℕ) : Finset ι :=
  (p.panel U pos t).filter fun u => |(pos u).re - p.seam j| < p.G / 2

/-- The two end guards form a single rank-one record. They fill the expanded
square outside the panel and therefore protect all four corners of the cut. -/
def guard (t : ℝ) (j : ℕ) : Finset ι :=
  (U \ p.panel U pos t).filter fun u =>
    |(pos u).re - p.seam j| < p.G / 2 + p.d ∧
    t - p.d < (pos u).im ∧ (pos u).im < t + p.G + p.d

/-- All records on the two wings with lower levels -G and w. -/
def pins : Finset ι :=
  records p.joints (p.guard U pos (-p.G)) (p.cut U pos (-p.G))
    (p.guard U pos p.w) (p.cut U pos p.w)

/-- The unmeasured part of the i-th period in one wing. -/
def block (t : ℝ) (i : ℕ) : Finset ι :=
  (p.panel U pos t \ p.pins U pos).filter fun u =>
    p.seam i ≤ (pos u).re ∧ (pos u).re < p.seam (i + 1)

/-- Comparison rectangle of length L+G+2d and depth G+2d. -/
def enlarged (t : ℝ) (i : ℕ) : Finset ι :=
  U.filter fun u =>
    p.seam i - p.G / 2 - p.d < (pos u).re ∧
    (pos u).re < p.seam (i + 1) + p.G / 2 + p.d ∧
    t - p.d < (pos u).im ∧ (pos u).im < t + p.G + p.d

omit [DecidableEq ι] in
theorem panel_sub (t : ℝ) : p.panel U pos t ⊆ U := filter_subset _ _

omit [DecidableEq ι] in
theorem cut_sub (t : ℝ) (j : ℕ) : p.cut U pos t j ⊆ p.panel U pos t := filter_subset _ _

theorem guard_sub (t : ℝ) (j : ℕ) : p.guard U pos t j ⊆ U :=
  (filter_subset _ _).trans sdiff_subset

omit [DecidableEq ι] in
theorem enlarged_sub (t : ℝ) (i : ℕ) : p.enlarged U pos t i ⊆ U := filter_subset _ _

theorem block_sub (t : ℝ) (i : ℕ) : p.block U pos t i ⊆ p.panel U pos t :=
  (filter_subset _ _).trans sdiff_subset

theorem block_enlarged (t : ℝ) (i : ℕ) : p.block U pos t i ⊆ p.enlarged U pos t i := by
  intro u hu
  obtain ⟨hm, ha, hb⟩ := mem_filter.mp hu
  obtain ⟨hU, hl, hh, _⟩ := mem_filter.mp (mem_sdiff.mp hm).1
  have := p.hG
  have := p.hd
  exact mem_filter.mpr ⟨hU, by linarith, by linarith, by linarith, by linarith⟩

omit [DecidableEq ι] in
theorem panel_disjoint : Disjoint (p.panel U pos (-p.G)) (p.panel U pos p.w) := by
  apply disjoint_left.mpr
  intro u hu hv
  linarith [(mem_filter.mp hu).2.2.1, (mem_filter.mp hv).2.1, p.hw]

omit [DecidableEq ι] in
theorem enlarged_disjoint (i : ℕ) :
    Disjoint (p.enlarged U pos (-p.G) i) (p.enlarged U pos p.w i) := by
  apply disjoint_left.mpr
  intro u hu hv
  linarith [(mem_filter.mp hu).2.2.2.2, (mem_filter.mp hv).2.2.2.1, p.hd, p.hdw]

end Layout
end UniqueCFT.Entropy.Partition
end
