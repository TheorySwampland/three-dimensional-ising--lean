module

public import UniqueCFT.Geometry.Sector.Level.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Doubling the denominator refines every cell, including both
tails. For each fixed point, all cells containing it are eventually
bounded by the reciprocal denominator in diameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

namespace Mesh

variable {m : ℕ}

def parent (i : Index (2*m)) : Index m := clamp m (i.val / 2)

private theorem parent_left (i : Index (2*m)) (h : (parent i).val ≠ lo m) :
    i.val ≠ lo (2*m) ∧ 2 * (parent i).val ≤ i.val := by
  have he : lo (2*m) = 4 * lo m := by simp [lo]; ring
  have h₀ : lo m ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  simp only [parent,clamp] at h ⊢
  omega

private theorem parent_right (i : Index (2*m)) (h : (parent i).val ≠ hi m) :
    i.val ≠ hi (2*m) ∧ i.val + 1 ≤ 2 * ((parent i).val + 1) := by
  have he : hi (2*m) = 4 * hi m := by simp [hi]; ring
  have h₀ : 0 ≤ hi m := sq_nonneg _
  have hl := lo_le_hi m
  simp only [parent,clamp] at h ⊢
  omega

theorem cell_subset (hm : 0 < m) (i : Index (2*m)) : cell i ⊆ cell (parent i) := by
  intro x hx
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ht : 0 < ((2*m:ℕ):ℝ) := by positivity
  refine ⟨or_iff_not_imp_left.mpr ?_,or_iff_not_imp_left.mpr ?_⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := parent_left i h
    have hl := (div_le_iff₀ ht).mp (hx.1.resolve_left h₁)
    have he : 2 * ((parent i).val:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast h₂
    rw [Nat.cast_mul,Nat.cast_ofNat] at hl
    exact (div_le_iff₀ hp).mpr (by linarith only [hl,he])
  intro h
  obtain ⟨h₁,h₂⟩ := parent_right i h
  have hr := (le_div_iff₀ ht).mp (hx.2.resolve_left h₁)
  have he : (i.val:ℝ) + 1 ≤ 2 * (((parent i).val:ℝ)+1) := by exact_mod_cast h₂
  rw [Nat.cast_mul,Nat.cast_ofNat] at hr
  exact (le_div_iff₀ hp).mpr (by linarith only [hr,he])

theorem small_cell (hm : 0 < m) {x y : ℝ} (hx : |x|+1 < (m:ℝ)) {i : Index m}
    (h : x ∈ cell i) (h' : y ∈ cell i) : |y-x| ≤ (m : ℝ)⁻¹ := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hl : lo m < hi m := neg_lt_self (show 0 < (m:ℤ)^2 by positivity)
  have h₁ : i.val ≠ lo m := by
    intro he
    have hu := (le_div_iff₀ hp).mp (h.2.resolve_left (he.trans_ne hl.ne))
    rw [he,lo,Int.cast_neg,Int.cast_pow,Int.cast_natCast] at hu
    have ha : 1-(m:ℝ) < x := by linarith only [hx,neg_le_abs x]
    have hb : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith only [mul_lt_mul_of_pos_right ha hp,hu,hb]
  have h₂ : i.val ≠ hi m := by
    intro he
    have hu := (div_le_iff₀ hp).mp (h.1.resolve_left (he.trans_ne hl.ne.symm))
    rw [he,hi,Int.cast_pow,Int.cast_natCast] at hu
    have ha : x < (m:ℝ) := by linarith only [hx,le_abs_self x]
    linarith only [mul_lt_mul_of_pos_right ha hp,hu]
  rw [← width i,abs_le]
  constructor <;> linarith only [h.1.resolve_left h₁,h.2.resolve_left h₂,
    h'.1.resolve_left h₁,h'.2.resolve_left h₂]

end Mesh

end UniqueCFT.Geometry.Sector.Level
end
