module

public import UniqueCFT.Analysis.FirstOrder
import Mathlib.Tactic.Linarith

/-! First-order bounds for sums with an explicit cost per term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FirstOrder

open Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {K : Set E} {C D : ℝ}

theorem of_variation (hc : Convex ℝ K) (hp : 0 ≤ C)
    (hf : ∀ x, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C)
    (hv : ∀ x ∈ K, ∀ y ∈ K, dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ C * dist y x) :
    FirstOrder f K C := by
  refine ⟨hb,?_,hv,?_⟩
  · intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact hc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) hb hx hy
  intro x hx y hy
  have hs (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * dist y x := by
    rw [← dist_eq_norm]
    have hd := mem_closedBall.mp (segment_subset_closedBall_left x y hz)
    exact (hv _ hx z (hc.segment_subset hx hy hz)).trans
      (mul_le_mul_of_nonneg_left (hd.trans_eq (dist_comm x y)) hp)
  have hm := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) hs (left_mem_segment ..) (right_mem_segment ..)
  rwa [Real.norm_eq_abs,← dist_eq_norm,mul_assoc,← sq] at hm

theorem linear (L : E →L[ℝ] ℝ) (hp : 0 ≤ C) (h : ∀ x y, dist (L x) (L y) ≤ C * dist x y) :
    FirstOrder L K C := by
  have hb : ‖L‖ ≤ C := L.opNorm_le_bound hp fun x => by
    simpa only [map_zero,dist_zero_right] using h x 0
  refine ⟨fun x _ => by rwa [L.hasFDerivAt.fderiv],fun x _ y _ => h y x,?_,?_⟩
  · intro x _ y _
    rw [L.hasFDerivAt.fderiv,L.hasFDerivAt.fderiv,dist_self]
    exact mul_nonneg hp dist_nonneg
  · intro x _ y _
    rw [L.hasFDerivAt.fderiv,map_sub,sub_self,abs_zero]
    exact mul_nonneg hp (sq_nonneg _)

theorem add (h : FirstOrder f K C) (h' : FirstOrder g K D)
    (hf : ∀ x, DifferentiableAt ℝ f x) (hg : ∀ x, DifferentiableAt ℝ g x) :
    FirstOrder (fun x => f x + g x) K (C+D) := by
  have hd (x) : fderiv ℝ (fun y => f y + g y) x =
      fderiv ℝ f x + fderiv ℝ g x := ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
  constructor
  · intro x hx
    rw [hd]
    exact (norm_add_le _ _).trans (add_le_add (h.bound x hx) (h'.bound x hx))
  · intro x hx y hy
    rw [add_mul]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (h.change x hx y hy) (h'.change x hx y hy))
  · intro x hx y hy
    rw [hd,hd,add_mul]
    exact (dist_add_add_le _ _ _ _).trans
      (add_le_add (h.variation x hx y hy) (h'.variation x hx y hy))
  · intro x hx y hy
    rw [hd,add_apply,add_mul,show f y + g y - (f x + g x) -
      (fderiv ℝ f x (y-x) + fderiv ℝ g x (y-x)) =
      f y - f x - fderiv ℝ f x (y-x) + (g y - g x - fderiv ℝ g x (y-x)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h.error x hx y hy) (h'.error x hx y hy))

theorem sum {I : Type*} (S : Finset I) (F : I → E → ℝ)
    (hf : ∀ i x, DifferentiableAt ℝ (F i) x) (h : ∀ i, FirstOrder (F i) K C) :
    FirstOrder (fun x => ∑ i ∈ S, F i x) K (S.card * C) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact linear (K := K) (0 : E →L[ℝ] ℝ) (le_refl (0:ℝ)) (by simp)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_ * C) C]
    exact (h i).add ih (hf i)
      (fun x => (HasFDerivAt.fun_sum (u := S) fun j _ => (hf j x).hasFDerivAt).differentiableAt)

end UniqueCFT.FirstOrder
end
