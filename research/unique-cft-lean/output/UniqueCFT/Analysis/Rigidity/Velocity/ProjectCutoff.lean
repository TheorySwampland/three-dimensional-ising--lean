module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectCost
public import UniqueCFT.Analysis.Rigidity.Velocity.Localize
public import UniqueCFT.Analysis.Rigidity.Velocity.Net
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A squared cutoff on a separated net. The quadratic variation
depends on the number of centers in a doubled ball, uniformly over
the total size of the net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Real
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z x y : E} {r k L : ℝ} {t : Finset E} {N : ℕ}

def spread (r k : ℝ) (B : E → Body E) (z : E) : Pass E where
  ball := B z
  center := z
  slope := k
  weight x := (cutoff z r r x)^2
  bounds _ := ⟨sq_nonneg _,pow_le_one₀ (cutoff_mem _ _ _ _).1 (cutoff_mem _ _ _ _).2⟩

def batch (r k : ℝ) (B : E → Body E) (t : Finset E) : List (Pass E) :=
  t.toList.map (spread r k B)

variable (B : E → Body E)

theorem spread_root (r k : ℝ) (z x : E) :
    √((spread r k B z).weight x) = cutoff z r r x :=
  Real.sqrt_sq (cutoff_mem _ _ _ _).1

theorem spread_full (hr : 0 < r) (hx : ‖x-z‖ ≤ r) :
    (spread r k B z).weight x = 1 := by
  simp only [spread,cutoff_one hr hx,one_pow]

theorem spread_active (hr : 0 < r) (h : 0 < (spread r k B z).weight x) :
    ‖x-z‖ < 2*r := by
  by_contra! hn
  rw [two_mul] at hn
  simp [spread,cutoff_zero hr hn] at h

theorem batch_ordered (r : ℝ) (t : Finset E) (hl : L ≤ k) :
    ordered L k (batch r k B t) := by
  unfold batch
  induction t.toList generalizing L with
  | nil => exact hl
  | cons z s ih => exact ⟨hl,ih le_rfl⟩

theorem batch_variation (r k : ℝ) (t : Finset E) (x y : E) :
    variationSq (batch r k B t) x y =
      ∑ z ∈ t, (cutoff z r r y-cutoff z r r x)^2 := by
  rw [batch,← Finset.sum_map_toList]
  induction t.toList with
  | nil => rfl
  | cons z l ih => rw [List.map_cons,variationSq,spread_root,spread_root,ih,
      List.map_cons,List.sum_cons]

def PackingBound (r : ℝ) (N : ℕ) (t : Finset E) : Prop :=
  ∀ x : E, (t.filter fun z => ‖x-z‖ < 2*r).card ≤ N

theorem batch_bound (k : ℝ) (hr : 0 < r) (h : PackingBound r N t) (x y : E) :
    variationSq (batch r k B t) x y ≤ 2*N*(‖y-x‖/r)^2 := by
  let s (u : E) := t.filter fun z => ‖u-z‖ < 2*r
  let a := s x ∪ s y
  have hc : a.card ≤ N+N := (Finset.card_union_le _ _).trans (Nat.add_le_add (h x) (h y))
  have hs : a ⊆ t := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have he (z : E) (hz : z ∈ t) (ha : z ∉ a) :
      (cutoff z r r y-cutoff z r r x)^2 = 0 := by
    have hx : r+r ≤ ‖x-z‖ := by
      rw [← two_mul]
      exact le_of_not_gt fun hh => ha (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hh⟩))
    have hy : r+r ≤ ‖y-z‖ := by
      rw [← two_mul]
      exact le_of_not_gt fun hh => ha (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hh⟩))
    simp [cutoff_zero hr hx,cutoff_zero hr hy]
  rw [batch_variation,← Finset.sum_subset hs he]
  have hh (z : E) (_ : z ∈ a) :
      (cutoff z r r y-cutoff z r r x)^2 ≤ (‖y-x‖/r)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (cutoff_diff z r hr x y) _
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [two_mul,← Nat.cast_add]
  exact Nat.cast_le.mpr hc

theorem packing_bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] : ∃ N : ℕ, ∀ r > (0:ℝ), ∀ t : Finset E,
      Net.Apart r t → PackingBound r N t := by
  obtain ⟨N,h⟩ := Net.packing E 2
  refine ⟨N,fun r hr t ht x => h r hr x _ ?_ ?_⟩
  · exact fun u hu v hv => ht u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
  intro y hy
  rw [norm_sub_rev]
  exact (Finset.mem_filter.mp hy).2.le

end UniqueCFT.Rigidity.Velocity.Pass
end
