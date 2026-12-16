module

public import UniqueCFT.Observation.MaskDeformationLimit
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! An interpolation weight for a newly adjoined deformation parameter.
Its Lipschitz constant in the fractional metric is exactly the inverse
distance to the previously prescribed finite set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

section Scalar

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {f : ∀ i, Ω i → ℝ} {C : ℝ}

theorem L2Bound.const_mul {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ}
    (h : L2Bound ν g C) (c : ℝ) : L2Bound ν (fun x => c * g x) (|c| * C) := by
  change L2Bound ν (c • g) _
  refine ⟨h.memLp.const_smul c, ?_⟩
  rw [MemLp.toLp_const_smul c h.memLp, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h.norm_le (abs_nonneg c)

theorem LimL2Bound.const_mul (h : LimL2Bound l μ f C) (c : ℝ) :
    LimL2Bound l μ (fun i x => c * f i x) (|c| * C) :=
  h.transform (φ := fun d => |c| * d) (by fun_prop)
    (Eventually.of_forall fun _ _ _ hi => hi.const_mul c)

end Scalar

namespace Deformation

variable {a b x y : Point 2} {α r : ℝ}

private theorem euclidean_radius (x : Point 2) : radius x = ‖WithLp.toLp 2 x‖ := by
  simp [radius, EuclideanSpace.norm_eq]

theorem radius_difference_pos (h : a ≠ b) : 0 < radius (a - b) := by
  rw [euclidean_radius, norm_pos_iff, ne_eq, WithLp.toLp_eq_zero, sub_eq_zero]
  exact h

theorem radius_triangle (a b c : Point 2) :
    radius (a - c) ≤ radius (a - b) + radius (b - c) := by
  simp only [euclidean_radius, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem radius_sub_comm (a b : Point 2) : radius (a - b) = radius (b - a) := by
  simp only [euclidean_radius, WithLp.toLp_sub]
  exact norm_sub_rev _ _

theorem abs_sub_rpow_radius_le (hα : 0 < α) (hα' : α ≤ 1) (a x y : Point 2) :
    |radius (a - x) ^ α - radius (a - y) ^ α| ≤ radius (x - y) ^ α := by
  have he (u v : Point 2) :
      radius (a - u) ^ α ≤ radius (a - v) ^ α + radius (v - u) ^ α :=
    (Real.rpow_le_rpow (Real.sqrt_nonneg _) (radius_triangle a v u) hα.le).trans
      (Real.rpow_add_le_add_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hα.le hα')
  have hx := he x y
  rw [radius_sub_comm y x] at hx
  rw [abs_sub_le_iff]
  constructor <;> linarith [he y x]

/-- A cone in the fractional Euclidean metric on the parameter space. -/
def weight (α : ℝ) (a : Point 2) (r : ℝ) (x : Point 2) : ℝ :=
  max (1 - radius (a - x) ^ α / r) 0

theorem weight_self (hα : 0 < α) (a : Point 2) (r : ℝ) : weight α a r a = 1 := by
  simp [weight, radius, Real.zero_rpow hα.ne']

theorem weight_zero (hr : 0 < r) (hx : r ≤ radius (a - x) ^ α) : weight α a r x = 0 := by
  exact max_eq_right (sub_nonpos.mpr ((one_le_div hr).mpr hx))

theorem weight_diff (hα : 0 < α) (hα' : α ≤ 1) (hr : 0 < r) (a x y : Point 2) :
    |weight α a r x - weight α a r y| * r ≤ radius (x - y) ^ α := by
  rw [← le_div_iff₀ hr]
  unfold weight
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right (abs_sub_rpow_radius_le hα hα' a x y) hr.le

end Deformation
end UniqueCFT.Observation
end
