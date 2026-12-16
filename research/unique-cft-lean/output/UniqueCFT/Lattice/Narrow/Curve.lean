module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Covering a tube around a curve of bounded variation. Parameter bins
use accumulated variation, so corners, repetitions and variable speed
require no special treatment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open Set

variable {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {u v δ s : ℝ}

/-- A point of the closed tube, with an actual witness on the curve. -/
def InTube (γ : ℝ → E) (u v δ : ℝ) (z : E) : Prop :=
  ∃ t ∈ Icc u v, dist z (γ t) ≤ δ

/-- Distance is bounded by the increase in the variation parameter. -/
theorem chord_le (hγ : BoundedVariationOn γ (Icc u v)) {p q : ℝ}
    (hp : p ∈ Icc u v) (hq : q ∈ Icc u v) (hpq : p ≤ q) :
    dist (γ p) (γ q) ≤ variationOnFromTo γ (Icc u v) u q -
      variationOnFromTo γ (Icc u v) u p := by
  rw [variationOnFromTo.sub_right hγ.locallyBoundedVariationOn (left_mem_Icc.mpr
    (hp.1.trans hp.2)) hq hp, variationOnFromTo.eq_of_le _ _ hpq]
  exact (hγ.mono inter_subset_left).dist_le ⟨hp, le_rfl, hpq⟩ ⟨hq, hpq, le_rfl⟩

theorem InTube.dist_le (hγ : BoundedVariationOn γ (Icc u v)) {x y : E}
    (hx : InTube γ u v δ x) (hy : InTube γ u v δ y) :
    dist x y ≤ (eVariationOn γ (Icc u v)).toReal + 2 * δ := by
  obtain ⟨p, hp, hx'⟩ := hx
  obtain ⟨q, hq, hy'⟩ := hy
  rw [dist_comm] at hy'
  linarith only [hx', hy', hγ.dist_le hp hq, dist_triangle x (γ p) (γ q),
    dist_triangle x (γ q) y]

private theorem same_bin (hγ : BoundedVariationOn γ (Icc u v))
    {p q : ℝ} {j : ℕ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v)
    (hp' : variationOnFromTo γ (Icc u v) u p ∈ Ico (j * s) ((j + 1 : ℝ) * s))
    (hq' : variationOnFromTo γ (Icc u v) u q ∈ Ico (j * s) ((j + 1 : ℝ) * s)) :
    dist (γ p) (γ q) ≤ s := by
  rcases le_total p q with h | h
  · linarith only [chord_le hγ hp hq h, hp'.1, hq'.2]
  · rw [dist_comm]
    linarith only [chord_le hγ hq hp h, hq'.1, hp'.2]

/-- Any finite sample of the tube is covered by at most 1 + length/s
sets of diameter at most s + 2δ. The sets may overlap. -/
theorem curve_cover {V : Type*} (S : Finset V) (pos : V → E)
    (hγ : BoundedVariationOn γ (Icc u v)) (hs : 0 < s)
    (ht : ∀ i ∈ S, InTube γ u v δ (pos i)) :
    ∃ (m : ℕ) (P : ℕ → Finset V),
      (m : ℝ) * s ≤ (eVariationOn γ (Icc u v)).toReal + s ∧
      (∀ j ∈ Finset.range m, P j ⊆ S) ∧
      (∀ i ∈ S, ∃ j ∈ Finset.range m, i ∈ P j) ∧
      (∀ j ∈ Finset.range m, ∀ i ∈ P j, ∀ k ∈ P j, dist (pos i) (pos k) ≤ s + 2 * δ) := by
  classical
  let L := (eVariationOn γ (Icc u v)).toReal
  let t := variationOnFromTo γ (Icc u v) u
  let P (j : ℕ) := S.filter fun i => ∃ r ∈ Icc u v, dist (pos i) (γ r) ≤ δ ∧
    t r ∈ Ico (j * s) ((j + 1 : ℝ) * s)
  refine ⟨⌊L / s⌋₊ + 1, P, ?_, fun _ _ => Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hs).mp
      (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hs.le))) le_rfl
  · intro i hi
    obtain ⟨r, hr, hx⟩ := ht i hi
    have ht' : 0 ≤ t r := variationOnFromTo.nonneg_of_le _ _ hr.1
    have hu : t r ≤ L := (le_abs_self (t r)).trans (variationOnFromTo.abs_le_eVariationOn hγ)
    refine ⟨⌊t r / s⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hu hs.le))), Finset.mem_filter.mpr
      ⟨hi, r, hr, hx, (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg ht' hs.le)), ?_⟩⟩
    exact (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  · intro j _ i hi k hk
    obtain ⟨_, r, hr, hl, ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, r', hr', hl', ha'⟩ := Finset.mem_filter.mp hk
    rw [dist_comm] at hl'
    linarith only [hl, hl', same_bin hγ hr hr' ha ha',
      dist_triangle (pos i) (γ r) (γ r'), dist_triangle (pos i) (γ r') (pos k)]

end UniqueCFT.Narrow
end
