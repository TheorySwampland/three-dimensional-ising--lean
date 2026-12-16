module

public import UniqueCFT.Geometry.Sector.Corners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An outward change of a constant cut is an inward change of its
inverse radius. Moving a separating direction to infinity turns the
constant background into a quadratic with zero minimum. Raising this
minimum gives four ordinary positive disk cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Filter Set Wedge
open scoped Topology

/-- Two outward changes on opposite sides of a gap. They need not
have bounded support at the other ends. -/
structure Outward (c d z : ℝ) (A B : Profile) : Prop where
  left : Continuous A
  right : Continuous B
  left_bound : ∀ y, A y ∈ Icc c d
  right_bound : ∀ y, B y ∈ Icc c d
  gap : ∃ η : ℝ, 0 < η ∧ (∀ y, z-η ≤ y → A y = d) ∧ (∀ y, y ≤ z+η → B y = d)

namespace Outward

def reverse (z : ℝ) (F : Profile) : Profile := fun r => r^2 * F (z - 1/r)

def raised (z ε : ℝ) (F : Profile) : Profile := fun r => ε + reverse z F r

variable {c d z ε : ℝ} {F A B : Profile}

theorem continuous_reverse (hc : 0 < c) (z : ℝ) (hf : Continuous F)
    (hb : ∀ y, F y ∈ Icc c d) : Continuous (reverse z F) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  by_cases hr : r = 0
  · subst r
    change Tendsto _ _ _
    rw [show reverse z F 0 = 0 from by simp [reverse]]
    have hu : Tendsto (fun r : ℝ => r^2 * d) (𝓝 0) (𝓝 0) := by
      simpa using ((continuousAt_id.pow 2).mul_const d).tendsto (x := (0:ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · exact fun r => mul_nonneg (sq_nonneg _) (hc.le.trans (hb _).1)
    · exact fun r => mul_le_mul_of_nonneg_left (hb _).2 (sq_nonneg _)
  exact (continuousAt_id.pow 2).mul
    (hf.continuousAt.comp (continuousAt_const.sub (continuousAt_const.div continuousAt_id hr)))

theorem fit (hc : 0 < c) (z ε : ℝ) (hf : Continuous F) (hb : ∀ y, F y ∈ Icc c d) :
    Fits ε d 0 (raised z ε F) where
  continuous := continuous_const.add (continuous_reverse hc z hf hb)
  lower y := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hc.le.trans (hb _).1))
  upper y := by
    simp only [raised,reverse,parabola,sub_zero]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (hb _).2 (sq_nonneg _)).trans_eq
      (mul_comm _ _)) _

theorem span (h : Outward c d z A B) : c ≤ d := (h.left_bound z).1.trans (h.left_bound z).2

theorem both_bound (h : Outward c d z A B) (y : ℝ) : (A ⊓ B) y ∈ Icc c d :=
  ⟨le_min (h.left_bound y).1 (h.right_bound y).1,
    (min_le_left _ _).trans (h.left_bound y).2⟩

theorem corners (h : Outward c d z A B) (hc : 0 < c) (ε : ℝ) :
    Corners ε d 0 (raised z ε (A ⊓ B)) (raised z ε A)
      (raised z ε B) (raised z ε (fun _ => d)) := by
  obtain ⟨η,hη,hl,hr⟩ := h.gap
  have h₁ (r : ℝ) (hu : r ≤ 0) : A (z - 1/r) = d :=
    hl _ (sub_le_sub_left ((div_nonpos_of_nonneg_of_nonpos zero_le_one hu).trans hη.le) _)
  have h₂ (r : ℝ) (hu : 0 ≤ r) : B (z - 1/r) = d :=
    hr _ ((sub_le_self z (div_nonneg zero_le_one hu)).trans (le_add_of_nonneg_right hη.le))
  refine ⟨fit hc z ε (h.left.min h.right) h.both_bound,fit hc z ε h.left h.left_bound,
    fit hc z ε h.right h.right_bound,fit hc z ε continuous_const (fun _ => ⟨h.span,le_rfl⟩),
    fun r hl' => ?_,fun r hl' => ?_,fun r hr' => ?_,fun r hr' => ?_⟩
  · simp only [raised,reverse,Pi.inf_apply,h₁ r hl',inf_of_le_right (h.right_bound _).2]
  · simp only [raised,reverse,h₁ r hl']
  · simp only [raised,reverse,Pi.inf_apply,h₂ r hr',inf_of_le_left (h.left_bound _).2]
  · simp only [raised,reverse,h₂ r hr']

end Outward
end UniqueCFT.Geometry.Sector
end
