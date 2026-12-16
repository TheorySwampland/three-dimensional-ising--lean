module

public import UniqueCFT.Geometry.Sector.Region
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A quadratic lower tail on one side suffices to make the extra
vertical restriction redundant. Openness of the cone upgrades the
asymptotic weak inequality to strict inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set Filter
open scoped Topology

theorem quadratic_tail (t a b : ℝ) :
    Tendsto (fun y : ℝ => (t*y^2 + a*y + b) / y^2) atTop (𝓝 t) := by
  have h : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := ((h.const_mul a).const_add t).add ((h.pow 2).const_mul b)
  rw [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  field_simp

theorem price_tail (p : Point) :
    Tendsto (fun y : ℝ => price p y / y^2) atTop (𝓝 (height 0 p)⁻¹) := by
  refine (quadratic_tail (height 0 p)⁻¹
    (-2 * (p.2.1 / depth 0 p) / height 0 p) (price p 0)).congr fun y => ?_
  simp only [price, div_eq_mul_inv]
  ring

variable {t : ℝ} {F : Profile}

/-- A lower comparison that is only valid eventually can be used
as a witness of the required quadratic growth. -/
theorem sector_eq_cone_of_growth (ht : 0 < t) {f : Profile}
    (hf : Tendsto (fun y : ℝ => f y / y^2) atTop (𝓝 t))
    (h : ∀ᶠ y in atTop, f y ≤ F y) :
    sector F t⁻¹ = cone F := by
  refine Subset.antisymm inter_subset_left (fun p hp => ⟨hp,?_⟩)
  have hn {q : Point} (hq : q ∈ cone F) : height 0 q ≤ t⁻¹ := by
    have hl : t ≤ (height 0 q)⁻¹ :=
      le_of_tendsto_of_tendsto hf (price_tail q) (h.mono fun y hy =>
        div_le_div_of_nonneg_right (hy.trans (cone_le hq y)) (sq_nonneg _))
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (cone_height hq)) ht).mpr hl
  let T (d : ℝ) : Point := (p.1, p.2.1, p.2.2 + d)
  have hc : Continuous T := by unfold T; fun_prop
  have h0 : T 0 ∈ cone F := by simpa [T] using hp
  obtain ⟨d,hd,hu⟩ := (eventually_mem_nhdsWithin.and
    (((hc.tendsto 0).eventually ((isOpen_cone F).eventually_mem h0)).filter_mono
      nhdsWithin_le_nhds) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ T d ∈ cone F).exists
  have hh := hn hu
  rw [show height 0 (T d) = height 0 p + d by simp only [height, depth, T]; ring] at hh
  exact (lt_add_of_pos_right _ hd).trans_le hh

theorem sector_eq_cone_of_limit (ht : 0 < t)
    (h : Tendsto (fun y : ℝ => F y / y^2) atTop (𝓝 t)) :
    sector F t⁻¹ = cone F :=
  sector_eq_cone_of_growth ht h (Eventually.of_forall fun _ => le_rfl)

theorem sector_eq_cone_of_tail (ht : 0 < t)
    (h : ∃ a b M : ℝ, ∀ y : ℝ, M ≤ y → t*y^2 + a*y + b ≤ F y) :
    sector F t⁻¹ = cone F := by
  obtain ⟨a,b,M,hh⟩ := h
  exact sector_eq_cone_of_growth (f := fun y => t*y^2 + a*y + b) ht
    (quadratic_tail t a b) ((eventually_ge_atTop M).mono hh)

end UniqueCFT.Geometry.Sector
end
