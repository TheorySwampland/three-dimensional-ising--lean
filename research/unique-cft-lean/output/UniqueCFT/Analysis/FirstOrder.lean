module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-! Uniform first-order estimates on a compact convex set in a real
Banach space. The bound can be shared by finitely many functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : Set E} {C D : ℝ}

structure FirstOrder (f : E → ℝ) (K : Set E) (C : ℝ) : Prop where
  bound : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C
  change : ∀ x ∈ K, ∀ y ∈ K, dist (f y) (f x) ≤ C * dist y x
  variation : ∀ x ∈ K, ∀ y ∈ K, dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ C * dist y x
  error : ∀ x ∈ K, ∀ y ∈ K, |f y - f x - fderiv ℝ f x (y-x)| ≤ C * (dist y x)^2

namespace FirstOrder

theorem mono (h : FirstOrder f K C) (hd : C ≤ D) : FirstOrder f K D where
  bound x hx := (h.bound x hx).trans hd
  change x hx y hy := (h.change x hx y hy).trans (mul_le_mul_of_nonneg_right hd dist_nonneg)
  variation x hx y hy := (h.variation x hx y hy).trans
    (mul_le_mul_of_nonneg_right hd dist_nonneg)
  error x hx y hy := (h.error x hx y hy).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))

theorem of_analytic (hf : ∀ x, AnalyticAt ℝ f x) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ C : ℝ, 0 ≤ C ∧ FirstOrder f K C := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ f) K :=
    fun x _ => (hf x).fderiv.contDiffAt.contDiffWithinAt
  obtain ⟨L,hL⟩ := h.exists_lipschitzOnWith one_ne_zero hc hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn h.continuousOn
  let C := max B (L:ℝ)
  have h0 : 0 ≤ C := L.coe_nonneg.trans (le_max_right _ _)
  have hb (x) (hx : x ∈ K) : ‖fderiv ℝ f x‖ ≤ C := (hB x hx).trans (le_max_left _ _)
  have hv (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ C * dist y x :=
    (hL.dist_le_mul y hy x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  refine ⟨C,h0,hb,?_,hv,?_⟩
  · intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact hc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hf z).differentiableAt) hb hx hy
  intro x hx y hy
  have hs (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * dist y x := by
    rw [← dist_eq_norm]
    have hd := mem_closedBall.mp (segment_subset_closedBall_left x y hz)
    exact (hv _ hx z (hc.segment_subset hx hy hz)).trans
      (mul_le_mul_of_nonneg_left (hd.trans_eq (dist_comm x y)) h0)
  have hm := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hf z).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hs
    (left_mem_segment ..) (right_mem_segment ..)
  rwa [Real.norm_eq_abs,← dist_eq_norm,mul_assoc,← sq] at hm

theorem finite {I : Type*} [Fintype I] (g : I → E → ℝ) (hg : ∀ i x, AnalyticAt ℝ (g i) x)
    (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, FirstOrder (g i) K C := by
  choose B hb h using fun i => of_analytic (hg i) hK hc
  exact ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hb i),fun i =>
    (h i).mono (Finset.single_le_sum (f := B) (fun j _ => hb j) (Finset.mem_univ i))⟩

end FirstOrder
end UniqueCFT
end
