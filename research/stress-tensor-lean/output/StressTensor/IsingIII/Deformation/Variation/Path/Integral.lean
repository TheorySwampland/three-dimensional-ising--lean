module

public import StressTensor.IsingIII.Deformation.Variation.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

/-! Integration on the unit path space is a continuous linear operation.
Restricting an autonomous trajectory to a short segment gives its integral
equation on this one common interval, including negative times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation.Variation.Path

open QFTInfra.Foundation Set

theorem continuous_extension (γ : C(Icc (0 : ℝ) 1, Point 2)) :
    Continuous (fun x => γ (projIcc 0 1 zero_le_one x)) :=
  γ.continuous.comp continuous_projIcc

def primitive : C(Icc (0 : ℝ) 1, Point 2) →ₗ[ℝ] C(Icc (0 : ℝ) 1, Point 2) where
  toFun γ := ⟨fun u => ∫ x in (0 : ℝ)..u.val, γ (projIcc 0 1 zero_le_one x),
    (intervalIntegral.differentiable_integral_of_continuous (a := 0)
      (continuous_extension γ)).continuous.comp continuous_subtypeVal⟩
  map_add' γ η := by
    apply ContinuousMap.ext
    intro u
    exact intervalIntegral.integral_add ((continuous_extension γ).intervalIntegrable _ _)
      ((continuous_extension η).intervalIntegrable _ _)
  map_smul' t γ := by
    apply ContinuousMap.ext
    intro u
    exact intervalIntegral.integral_smul t (fun x => γ (projIcc 0 1 zero_le_one x))

/-- The primitive starting at zero as an operator on continuous paths. -/
def integral : C(Icc (0 : ℝ) 1, Point 2) →L[ℝ] C(Icc (0 : ℝ) 1, Point 2) :=
  primitive.mkContinuous 1 (by
    intro γ
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg γ)).mpr
    intro u
    change ‖∫ x in (0 : ℝ)..u.val, γ (projIcc 0 1 zero_le_one x)‖ ≤ ‖γ‖
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖γ‖)
      (fun _ _ => γ.norm_coe_le_norm _)).trans ?_
    rw [sub_zero, abs_of_nonneg u.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) u.property.2)

theorem integral_apply (γ : C(Icc (0 : ℝ) 1, Point 2)) (u : Icc (0 : ℝ) 1) :
    integral γ u = ∫ x in (0 : ℝ)..u.val, γ (projIcc 0 1 zero_le_one x) := rfl

/-- A rescaled trajectory satisfies the integral equation on the unit
interval. The scale t may be zero or negative. -/
theorem rescale_eq {V : Point 2 → Point 2} (hv : Continuous V)
    {α : ℝ → Point 2} {t : ℝ} (ht : |t| < 1)
    (hd : ∀ s : ℝ, |s| < 1 → HasDerivAt α (V (α s)) s) :
    ∃ γ : C(Icc (0 : ℝ) 1, Point 2), (∀ u, γ u = α (t * u.val)) ∧
      γ = ContinuousMap.const _ (α 0) +
        t • integral ((⟨V,hv⟩ : C(Point 2, Point 2)).comp γ) := by
  have hd' (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => α (t * r)) (t • V (α (t * u))) u := by
    have htu : |t * u| < 1 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans_lt ht
    have hmul : HasDerivAt (fun r : ℝ => t * r) t u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul t
    exact (hd _ htu).scomp u hmul
  have hc : ContinuousOn (fun r => α (t * r)) (Icc (0 : ℝ) 1) :=
    fun u hu => (hd' u hu).continuousAt.continuousWithinAt
  let γ : C(Icc (0 : ℝ) 1, Point 2) := ⟨_,hc.domRestrict⟩
  let W := (⟨V,hv⟩ : C(Point 2, Point 2)).comp γ
  refine ⟨γ,fun _ => rfl,?_⟩
  apply ContinuousMap.ext
  intro u
  have hFTC : (∫ x in (0 : ℝ)..u.val, t • W (projIcc 0 1 zero_le_one x)) =
      α (t * u.val) - α (t * 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => α (t * r)) ?_
      (((continuous_extension W).const_smul t).intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le u.property.1] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.trans u.property.2⟩
    rw [projIcc_of_mem _ hx']
    exact hd' x hx'
  rw [mul_zero, intervalIntegral.integral_smul] at hFTC
  rw [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply, integral_apply]
  exact (congrArg (α 0 + ·) hFTC).trans (add_sub_cancel _ _) |>.symm

end StressTensor.IsingIII.Deformation.Variation.Path
end
