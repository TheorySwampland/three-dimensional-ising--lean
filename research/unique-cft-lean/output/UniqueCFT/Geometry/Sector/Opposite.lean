module

public import UniqueCFT.Geometry.Sector.Puncture
public import UniqueCFT.Geometry.Wedge.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exterior as a translated opposite quadratic cut

The minimizing point of the two transverse squares gives the strict
boundary inequality. Conversely the same inequality on an open set
gives membership in the interior of all the profile constraints.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set

theorem two_squares {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (x y : ℝ) :
    x^2/(q+r) ≤ (x-y)^2/q + y^2/r := by
  have hh := add_pos hq hr
  field_simp
  nlinarith only [sq_nonneg (q*y-r*(x-y))]

theorem region_neg_quad {A : ℝ} (ha : 0 < A) :
    region (-(quad A⁻¹)) =
      {p : Point | 0 < p.1 ∧ 0 < p.2.2*(p.1+A) + p.2.1^2} := by
  apply Subset.antisymm
  · intro p hp
    have hq := pos_of_mem hp
    let y := (A * p.2.1 + p.1*0)/(p.1+A)
    have he : (p.2.1-y)^2 / p.1 + (0-y)^2 / A = (p.2.1-0)^2 / (p.1+A) :=
      crossing hq ha p.2.1 0
    rw [zero_sub,neg_sq,sub_zero,div_eq_inv_mul (y^2)] at he
    have hm := lt_cover hp y
    rw [Pi.neg_apply, quad_apply, cover] at hm
    have hi : -p.2.2 < p.2.1^2/(p.1+A) := by linarith only [he,hm]
    rw [lt_div_iff₀ (add_pos hq ha)] at hi
    exact ⟨hq,by linarith only [hi]⟩
  · rw [region]
    refine interior_maximal ?_ ?_
    · intro p hp
      have hq : 0 < p.1 := hp.1
      have hm : -p.2.2 ≤ p.2.1^2/(p.1+A) := by
        rw [le_div_iff₀ (add_pos hq ha)]
        linarith only [hp.2]
      refine ⟨hq,?_⟩
      intro y
      rw [Pi.neg_apply, quad_apply, cover]
      have he := hm.trans (two_squares hq ha p.2.1 y)
      rw [div_eq_inv_mul (y^2)] at he
      linarith only [he]
    · rw [Set.ofPred_and]
      exact (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const (by fun_prop))

theorem exterior_eq {d : ℝ} (hd : 0 < d) :
    exterior d⁻¹ = shifted (d⁻¹,0,0) (opposite (quad d)) := by
  have ha := inv_pos.mpr hd
  have hr := region_neg_quad ha
  rw [inv_inv] at hr
  ext p
  change (d⁻¹ < depth 0 p ∧ height 0 p < 0) ↔
    reflect (p.1+d⁻¹,p.2.1+0,p.2.2+0) ∈ region (-(quad d))
  rw [hr]
  simp only [mem_ofPred_eq, reflect, add_zero, height, depth, zero_sub]
  have he : d⁻¹ < -p.1 ↔ 0 < -(p.1+d⁻¹) := by constructor <;> intro h <;> linarith
  rw [← he]
  apply and_congr_right
  intro h
  rw [sub_neg, lt_div_iff₀ (ha.trans h)]
  constructor <;> intro hh <;> linarith

end UniqueCFT.Geometry.Sector
end
