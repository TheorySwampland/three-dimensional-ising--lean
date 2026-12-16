module

public import UniqueCFT.Analysis.Rigidity.Velocity.RateRay
public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! A decreasing log-radius blend of speeds admits one common affine
slope on all chords. The estimate survives a fixed change of center
and any common translation of the prescribed velocities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

open Set
open scoped RealInnerProductSpace

variable {u : ℝ → ℝ} {C L : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem increment (h : Blend u C L) (hL : 0 ≤ L) (x y : E) :
    Increment ((C+1)/2) (1-L) x y (ray u x) (ray u y) := by
  obtain ⟨k,hk,he⟩ := h.chord hL x y
  have ha : |k-(C+1)/2| ≤ (C-1)/2 :=
    abs_le.mpr ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
  unfold Increment
  rw [show ray u y-ray u x-((C+1)/2) • (y-x) =
      (ray u y-ray u x-k • (y-x)) + (k-(C+1)/2) • (y-x) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add he (mul_le_mul_of_nonneg_right ha (norm_nonneg _))).trans_eq (by ring)

theorem centered (h : Blend u C L) (hL : 0 ≤ L) (z v x y : E) :
    Increment ((C+1)/2) (1-L) x y (v + ray u (x-z)) (v + ray u (y-z)) := by
  have ht := h.increment hL (x-z) (y-z)
  unfold Increment at ht ⊢
  rw [add_sub_add_left_eq_sub]
  rwa [sub_sub_sub_cancel_right] at ht

theorem centered_neg (h : Blend u C L) (hL : 0 ≤ L) (z v x y : E) :
    ⟪y-x,(v - ray u (y-z)) - (v - ray u (x-z))⟫ ≤ -(1-L)*‖y-x‖^2 := by
  have ht := h.ray_mono hL (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at ht
  rw [sub_sub_sub_cancel_left,← neg_sub (ray u (y-z)) (ray u (x-z)),inner_neg_right,neg_mul]
  exact neg_le_neg ht

end UniqueCFT.Rigidity.Velocity.Blend
end
