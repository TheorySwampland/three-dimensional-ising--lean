module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectEdge
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The piecewise affine field has a specified value at time zero.
The interpolation weights give the exact linear tail estimate there.
The edge bound consequently extends to a zero endpoint with the
same constant as for positive times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {U : ℕ → E → E} {V : E → E} {N : ℕ}
    {q R δ ε : ℝ} {F : E → ℝ} {x y : E}

theorem curve_edge_zero (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (ht : ∀ n, Tower S N q R δ U n)
    (hlim : ∀ z ∈ S, ∀ i, ‖V z-U i z‖ ≤ (2*δ/(1-q))*(q^i*R))
    (hp : ∀ t ∈ Ioc (0:ℝ) R, ∀ i : ℕ, t ≤ q^i*R → ∀ j ≤ i+1,
      -(ε/2)*(-Real.log t) ≤ lowerAt N q R δ j)
    (hx : x ∈ S) (hy : y ∈ S) (hFx : F x ∈ Icc (0:ℝ) R)
    (hFy : F y ∈ Icc (0:ℝ) R) (hz : 0 < max (F x) (F y)) (hd : |F y-F x| ≤ ‖y-x‖)
    (hbound : 2*δ/(1-q) ≤ ε/2*(-Real.log R)) :
    -ε*(-Real.log (max (F x) (F y)))*‖y-x‖^2 ≤
      ⟪y-x,closedCurve q R U V (F y) y-closedCurve q R U V (F x) x⟫ := by
  let t := max (F x) (F y)
  have hs : t ∈ Ioc (0:ℝ) R := ⟨hz,max_le hFx.2 hFy.2⟩
  obtain ⟨i,a,ha,_,hi,he⟩ := curve_index hq hR hs U
  have h₁ := closed_change hq hR hFx (Ioc_subset_Icc_self hs)
    (fun k => (ht (k+1)).move k (Nat.lt_succ_self k) x hx) (hlim x hx)
  have h₂ := closed_change hq hR hFy (Ioc_subset_Icc_self hs)
    (fun k => (ht (k+1)).move k (Nat.lt_succ_self k) y hy) (hlim y hy)
  rw [closed_pos hz] at h₁ h₂
  have hm : -(ε/2)*(-Real.log t)*‖y-x‖^2 ≤
      ⟪y-x,curve q R U t y-curve q R U t x⟫ := by
    rw [he y,he x]
    exact (ht (i+1)).edge (hp _ hs i hi) hx hy ha
  have hsum : |F y-t| + |F x-t| = |F y-F x| := by
    unfold t
    rcases le_total (F x) (F y) with h|h
    · rw [max_eq_right h,sub_self,abs_zero,zero_add,abs_sub_comm]
    rw [max_eq_left h,sub_self,abs_zero,add_zero]
  let D := 2*δ/(1-q)
  have hD : 0 ≤ D := div_nonneg (by positivity) (sub_nonneg.mpr hq.2.le)
  have hb : D ≤ ε/2*(-Real.log t) := hbound.trans (mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log hz hs.2)) (by positivity))
  have hh : ‖(closedCurve q R U V (F y) y-closedCurve q R U V (F x) x)-
      (curve q R U t y-curve q R U t x)‖ ≤ D*‖y-x‖ := by
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
    rw [← mul_add,hsum]
    exact mul_le_mul_of_nonneg_left hd hD
  have hl := (abs_real_inner_le_norm (y-x) _).trans (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
  rw [inner_sub_right] at hl
  change -ε*(-Real.log t)*‖y-x‖^2 ≤ _
  linarith only [hm,(abs_le.mp hl).1]

end UniqueCFT.Rigidity.Velocity.Pass
end
