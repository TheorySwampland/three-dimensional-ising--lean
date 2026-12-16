module

public import UniqueCFT.Geometry.Sector.Region
public import UniqueCFT.Geometry.Cone.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Comparing a null direction with the inverse radius

Homogenizing the quadratic test also includes the missing vertical
direction. The resulting sharp bound is the light coordinate of the
test point along the selected spatial direction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open scoped Topology

def light (c s : ℝ) (p : Point) : ℝ :=
  c^2 * depth 0 p - 2*c*s*p.2.1 + s^2 * p.2.2

def determinant (p : Point) : ℝ := depth 0 p * p.2.2 - p.2.1^2

def quadratic (p : Point) (u v : ℝ) : ℝ :=
  p.2.2 * u^2 - 2*p.2.1*u*v + depth 0 p * v^2

variable {p : Point} {t : ℝ}

theorem determinant_pos (hd : 0 < depth 0 p) (hh : 0 < height 0 p) :
    0 < determinant p := by
  rw [determinant,sub_pos,mul_comm]
  exact (div_lt_iff₀ hd).mp (sub_pos.mp hh)

theorem price_eq (hd : 0 < depth 0 p) (hh : 0 < height 0 p) (y : ℝ) :
    price p y = quadratic p 1 y / determinant p := by
  have he : height 0 p = determinant p / depth 0 p := by
    unfold height determinant
    field_simp
  have hΔ := determinant_pos hd hh
  rw [price,he]
  field_simp
  unfold determinant quadratic
  ring

theorem price_pos (hd : 0 < depth 0 p) (hh : 0 < height 0 p) (y : ℝ) :
    0 < price p y :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr hd) (div_nonneg (sq_nonneg _) hh.le)

/-- The error after clearing the denominator is an exact square. -/
theorem light_bound (hd : 0 < depth 0 p) (hh : 0 < height 0 p) (c s y : ℝ) :
    (c-s*y)^2 ≤ light c s p * price p y := by
  rw [price_eq hd hh,← mul_div_assoc,le_div_iff₀ (determinant_pos hd hh)]
  rw [← sub_nonneg,show light c s p * quadratic p 1 y - (c-s*y)^2 * determinant p =
      ((depth 0 p*c-p.2.1*s)*y + p.2.2*s-p.2.1*c)^2 by
        unfold light quadratic determinant; ring]
  exact sq_nonneg _

private theorem homogeneous (ht : 0 < t) (hd : 0 < depth 0 p) (hh : 0 < height 0 p)
    {c s : ℝ} (h : ∀ y : ℝ, (c-s*y)^2 / t ≤ price p y) (u v : ℝ) :
    determinant p * (c*u-s*v)^2 ≤ t * quadratic p u v := by
  have hn (x : ℝ) (hx : x ≠ 0) :
      determinant p * (c*x-s*v)^2 ≤ t * quadratic p x v := by
    have he := h (v/x)
    rw [price_eq hd hh,div_le_div_iff₀ ht (determinant_pos hd hh)] at he
    have hm := mul_le_mul_of_nonneg_right he (sq_nonneg x)
    refine le_trans (le_of_eq ?_) (hm.trans_eq ?_)
    · field_simp
    · unfold quadratic
      field_simp
  by_cases hu : u = 0
  · subst u
    have h₁ : Continuous (fun x : ℝ => determinant p * (c*x-s*v)^2) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => t * quadratic p x v) := by unfold quadratic; fun_prop
    exact le_of_tendsto_of_tendsto ((h₁.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((h₂.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).mono fun x hx =>
        hn x (ne_of_gt hx))
  exact hn _ hu

theorem light_le (ht : 0 < t) (hd : 0 < depth 0 p) (hh : 0 < height 0 p)
    {c s : ℝ} (h : ∀ y : ℝ, (c-s*y)^2 / t ≤ price p y) :
    light c s p ≤ t := by
  by_cases hl : 0 < light c s p
  · let u := depth 0 p*c-p.2.1*s
    let v := p.2.1*c-p.2.2*s
    have he := homogeneous ht hd hh h u v
    rw [show c*u-s*v = light c s p by unfold u v light; ring,
      show quadratic p u v = determinant p * light c s p by
        unfold u v quadratic determinant light; ring] at he
    apply le_of_mul_le_mul_right _ (mul_pos (determinant_pos hd hh) hl)
    exact (show light c s p * (determinant p * light c s p) =
      determinant p * light c s p ^ 2 by ring).trans_le he
  exact (not_lt.mp hl).trans ht.le

end UniqueCFT.Geometry.Sector
end
