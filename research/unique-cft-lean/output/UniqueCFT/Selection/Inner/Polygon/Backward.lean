module

public import UniqueCFT.Selection.Inner.Polygon.Discount
public import UniqueCFT.Selection.Inner.Polygon.Fundamental
import UniqueCFT.Selection.PotentialWeight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Backward comparison from an exact common endpoint. Fubini supplies
the integrable radial slices at almost every starting time, even for
error functions which are only integrable against the time kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


open Loop
namespace PolygonLabel

variable {α γ L t : ℝ} {X D : ℝ → ℝ}

theorem backward_joint (hα : 0 < α) (hγ : γ < 1) (hm : Measurable X)
    (hx : ∀ s, 0 ≤ X s) (hi : Weighted α X t) (L : ℝ) :
    Integrable (backward α γ X L t) (volume.prod (volume.restrict (Ioc 0 L))) := by
  have he := (backward_measurable hm α γ L t).stronglyMeasurable
  refine (integrable_prod_iff' he.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (backward_integrable hα hm hi γ L),?_⟩
  have hu := ((integrable_discount hα hγ).mono_set
    (Ioc_subset_Ioi_self : Ioc 0 L ⊆ Ioi (0:ℝ))).mul_const (exp (α*L) * smooth α X t)
  refine Integrable.mono_nonneg hu he.norm.integral_prod_left'.aestronglyMeasurable
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  simp only [Real.norm_of_nonneg (backward_nonneg hα hx γ L t _ hw.1.le)]
  exact backward_bound hα hm hx hi γ hw

theorem backward_integral_le (hα : 0 < α) (hγ : γ < 1) (hm : Measurable X)
    (hx : ∀ s, 0 ≤ X s) (hi : Weighted α X t) (L : ℝ) :
    (∫ s, ∫ w in Ioc 0 L, backward α γ X L t (s,w)) ≤
      discountMass α γ * (exp (α*L) * smooth α X t) := by
  have hj := backward_joint hα hγ hm hx hi L
  rw [integral_integral_swap (f := fun s w => backward α γ X L t (s,w)) hj]
  have hu := ((integrable_discount hα hγ).mono_set
    (Ioc_subset_Ioi_self : Ioc 0 L ⊆ Ioi (0:ℝ))).mul_const (exp (α*L) * smooth α X t)
  refine (integral_mono_ae hj.integral_prod_right hu
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hw => backward_bound hα hm hx hi γ hw)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integral_discount_le hα hγ L)
    (mul_nonneg (exp_pos _).le (smooth_nonneg hα hx t))

/-- A pointwise comparison is needed only on integrable slices. -/
theorem smoothed_backward (hα : 0 < α) (hγ : γ < 1) (hm : Measurable X)
    (hx : ∀ s, 0 ≤ X s) (hi : Weighted α X t) (hd : Measurable D)
    (hp : ∀ s, 0 ≤ D s)
    (hb : ∀ s, IntegrableOn (fun w => endpointKernel γ w * X (s+L-w)) (Ioc 0 L) →
      D s ≤ ∫ w in Ioc 0 L, endpointKernel γ w * X (s+L-w)) :
    Weighted α D t ∧ smooth α D t ≤ discountMass α γ * (exp (α*L) * smooth α X t) := by
  have hj := backward_joint hα hγ hm hx hi L
  have hh : ∀ᵐ s, timeKernel α s * D (t+s) ≤ ∫ w in Ioc 0 L, backward α γ X L t (s,w) := by
    filter_upwards [hj.prod_right_ae] with s hs
    have hk := timeKernel_pos hα s
    have hf : IntegrableOn (fun w => endpointKernel γ w * X (t+s+L-w)) (Ioc 0 L) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk.ne') _).mp hs
    simp only [backward,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hf) hk.le
  have hy : Weighted α D t :=
    hj.integral_prod_left.mono_nonneg
      ((measurable_kernel α).mul (hd.comp (measurable_const.add measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (timeKernel_nonneg hα _) (hp _)) hh
  exact ⟨hy,(integral_mono_ae hy hj.integral_prod_left hh).trans
    (backward_integral_le hα hγ hm hx hi L)⟩

/-- Apply the same argument directly to two absolutely continuous
profiles with matching upper endpoints. -/
theorem compare_backward (hα : 0 < α) (hγ : γ < 1) (hm : Measurable X)
    (hx : ∀ s, 0 ≤ X s) (hi : Weighted α X t) (hd : Measurable D)
    (hp : ∀ s, 0 ≤ D s) (hL : 0 ≤ L)
    (hb : ∀ s, ∃ f g : ℝ → ℝ, D s = |f s - g s| ∧
      AbsolutelyContinuousOnInterval f s (s+L) ∧ AbsolutelyContinuousOnInterval g s (s+L) ∧
      f (s+L) = g (s+L) ∧ ∀ᵐ x ∂volume.restrict (Iio (s+L)),
        |deriv f x - deriv g x| ≤ endpointKernel γ (s+L-x) * X x) :
    Weighted α D t ∧ smooth α D t ≤ discountMass α γ * (exp (α*L) * smooth α X t) := by
  apply smoothed_backward (L := L) hα hγ hm hx hi hd hp
  intro s hs
  obtain ⟨f,g,hd',hf,hg,he,hb'⟩ := hb s
  have hu := fundamental (F := fun w => endpointKernel γ w * X (s+L-w))
    (le_add_of_nonneg_right hL) hf hg he (by simpa only [sub_sub_cancel] using hb')
    (by simpa using hs)
  simpa only [hd',add_sub_cancel_left] using hu

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
