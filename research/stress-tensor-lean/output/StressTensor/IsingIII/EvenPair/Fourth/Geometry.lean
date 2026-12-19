module

public import StressTensor.IsingIII.EvenPair.Fourth.Basic
public import StressTensor.IsingIII.RealTime.Separate.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A point outside two closed disks admits a small disk with a common
direction of escape from both separating lines. A fourth open region
then lies opposite all three selected wedges. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Fourth

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open QFTInfra.Foundation
open RealTime.Schur (region opposite)
open Metric Set Matrix

/-- The two inner wedge pairs need not have transverse normals.
The third pair separates all three bounded windows from a remote test. -/
structure Layout (K L S : Set ℂ) where
  e : Circle
  f : Circle
  g : Circle
  b : Point 2
  c : Point 2
  d : Point 2
  left : planeLift '' K ⊆ region e b
  right : planeLift '' L ⊆ region f c
  test : planeLift '' S ⊆ opposite e b ∩ opposite f c
  outer : planeLift '' (K ∪ L ∪ S) ⊆ region g d
  far : ((opposite e b ∩ opposite f c) ∩ opposite g d).Nonempty

/-- Signed outward normal coordinate in the sampling convention. -/
def height (e : Circle) (x : ℂ) : ℝ := -((e : ℂ) * x).re

theorem lift_region {e : Circle} {x y : ℂ} (h : height e x < height e y) :
    planeLift x ∈ region e (planeLift y) := by
  let u := (SpatialRotation.physical e).symm (planeLift x - planeLift y)
  refine ⟨u, Modular.Bisognano.wedge_mem.mpr ?_, ?_⟩
  · change |(SpatialRotation.matrix e⁻¹ *ᵥ (planeLift x - planeLift y)) 0| <
      (SpatialRotation.matrix e⁻¹ *ᵥ (planeLift x - planeLift y)) 1
    simp [SpatialRotation.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, planeLift]
    simp only [height, Complex.mul_re] at h
    linarith only [h]
  · change SpatialRotation.physical e u + planeLift y = _
    rw [show SpatialRotation.physical e u = planeLift x - planeLift y from
      (SpatialRotation.physical e).apply_symm_apply _, sub_add_cancel]

theorem lift_opposite {e : Circle} {x y : ℂ} (h : height e y < height e x) :
    planeLift x ∈ opposite e (planeLift y) := by
  rw [RealTime.Separate.opposite_eq]
  apply lift_region
  simp only [height, show ((-e : Circle) : ℂ) = -(e : ℂ) from rfl, neg_mul,
    Complex.neg_re, neg_neg]
  exact neg_lt_neg_iff.mp h

theorem height_diff (e : Circle) (x y : ℂ) :
    height e x - height e y = -((e : ℂ) * (x - y)).re := by
  rw [height, height, mul_sub, Complex.sub_re]
  ring

theorem height_le (e : Circle) (x y : ℂ) :
    height e x - height e y ≤ dist x y := by
  rw [height_diff, dist_eq_norm]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem align (x y : ℂ) : ∃ e : Circle, height e x - height e y = dist x y := by
  by_cases h : x = y
  · exact ⟨1, by rw [h, sub_self, dist_self]⟩
  have hn := sub_ne_zero.mpr h
  let e : Circle := ⟨-(‖x-y‖ : ℂ) / (x-y), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hn)])⟩
  refine ⟨e, ?_⟩
  rw [height_diff, show (e : ℂ) = -(‖x-y‖ : ℂ) / (x-y) from rfl,
    div_mul_cancel₀ _ hn, Complex.neg_re, Complex.ofReal_re, neg_neg, dist_eq_norm]

theorem height_take (e : Circle) (s : ℝ) : ∃ b : ℂ, height e b = s := by
  have he : (e : ℂ) ≠ 0 := norm_ne_zero_iff.mp ((Circle.norm_coe e).trans_ne one_ne_zero)
  refine ⟨(e : ℂ)⁻¹ * -(s : ℂ), ?_⟩
  rw [height, mul_inv_cancel_left₀ he, Complex.neg_re, Complex.ofReal_re, neg_neg]

theorem separator {q z : ℂ} {r : ℝ} (hq : q ∉ closedBall z r) :
    ∃ (e : Circle) (b : ℂ), planeLift '' closedBall z r ⊆ region e (planeLift b) ∧
      height e b < height e q := by
  obtain ⟨e, he⟩ := align q z
  have hq' := lt_of_not_ge (mt Metric.mem_closedBall.mpr hq)
  obtain ⟨b, hb⟩ := height_take e ((r + height e z + height e q) / 2)
  refine ⟨e, b, ?_, by linarith only [hb, he, hq']⟩
  rintro _ ⟨x, hx, rfl⟩
  apply lift_region
  linarith only [hb, he, hq', (height_le e x z).trans (Metric.mem_closedBall.mp hx)]

theorem height_ray (e : Circle) (q v : ℂ) (t : ℝ) :
    height e (q + t • v) = height e q + t * height e v := by
  rw [height, height, height, mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re,
    smul_eq_mul]
  ring

/-- Choose a unit direction parallel to the first boundary. Either it
or its negative also points away from the second disk. -/
theorem direction (e f : Circle) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ 0 ≤ height e v ∧ 0 ≤ height f v := by
  have he : (e : ℂ) ≠ 0 := norm_ne_zero_iff.mp ((Circle.norm_coe e).trans_ne one_ne_zero)
  let v := (e : ℂ)⁻¹ * Complex.I
  have hn : ‖v‖ = 1 := by rw [show v = _ from rfl, norm_mul, norm_inv, Circle.norm_coe,
    Complex.norm_I, inv_one, one_mul]
  have hv : height e v = 0 := by
    rw [height, show v = _ from rfl, mul_inv_cancel_left₀ he, Complex.I_re, neg_zero]
  have hm (a : Circle) : height a (-v) = -height a v := by
    rw [height, height, mul_neg, Complex.neg_re]
  rcases le_total 0 (height f v) with hf | hf
  · exact ⟨v, hn, hv.ge, hf⟩
  exact ⟨-v, by rw [norm_neg, hn], by rw [hm, hv, neg_zero], by rw [hm]; exact neg_nonneg.mpr hf⟩

theorem escape {q b c : ℂ} {e f : Circle} (he : height e b < height e q)
    (hf : height f c < height f q) {K : Set ℂ} (hk : IsCompact K) :
    ∃ (g : Circle) (d : Point 2), planeLift '' K ⊆ region g d ∧
      ((opposite e (planeLift b) ∩ opposite f (planeLift c)) ∩ opposite g d).Nonempty := by
  obtain ⟨v, hn, hv, hw⟩ := direction e f
  obtain ⟨g, hg⟩ := align v 0
  have hgv : height g v = 1 := by
    rw [show height g 0 = 0 by simp [height], sub_zero, dist_zero_right, hn] at hg
    exact hg
  have hcont : Continuous (height g) := by unfold height; fun_prop
  obtain ⟨m, hm⟩ := (hk.image hcont).bddAbove
  obtain ⟨d, hd⟩ := height_take g (m + 1)
  let t := max 0 (height g d - height g q) + 1
  have ht : 0 < t := (le_max_left _ _).trans_lt (lt_add_one _)
  refine ⟨g, planeLift d, ?_, planeLift (q + t • v), ⟨lift_opposite ?_, lift_opposite ?_⟩,
    lift_opposite ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    apply lift_region
    rw [hd]
    exact (show height g x ≤ m from hm ⟨x, hx, rfl⟩).trans_lt (lt_add_one _)
  · rw [height_ray]
    exact he.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le hv))
  · rw [height_ray]
    exact hf.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le hw))
  · rw [height_ray, hgv, mul_one, ← sub_lt_iff_lt_add']
    exact (le_max_right _ _).trans_lt (lt_add_one _)

/-- A full closed neighborhood of the exterior point works for every
operator tested there. Neither disk needs to be separated from the other. -/
theorem layout {q z w : ℂ} {r s : ℝ} (hq : q ∉ closedBall z r ∪ closedBall w s) :
    ∃ δ : ℝ, 0 < δ ∧ Nonempty (Layout (closedBall z r) (closedBall w s) (closedBall q δ)) := by
  obtain ⟨e, b, hz, he⟩ := separator (show q ∉ closedBall z r from fun h => hq (.inl h))
  obtain ⟨f, c, hw, hf⟩ := separator (show q ∉ closedBall w s from fun h => hq (.inr h))
  have ho := ((RealTime.Schur.open_opposite e (planeLift b)).inter
    (RealTime.Schur.open_opposite f (planeLift c))).preimage continuous_planeLift
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.mp ho q ⟨lift_opposite he, lift_opposite hf⟩
  obtain ⟨g, d, hu, hn⟩ := escape he hf
    (((isCompact_closedBall z r).union (isCompact_closedBall w s)).union
      (isCompact_closedBall q (t/2)))
  exact ⟨t/2, half_pos ht, ⟨⟨e, f, g, planeLift b, planeLift c, d, hz, hw,
    image_subset_iff.mpr ((closedBall_subset_ball (half_lt_self ht)).trans hsub), hu, hn⟩⟩⟩

end StressTensor.IsingIII.EvenPair.Fourth
end
