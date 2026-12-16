module

public import UniqueCFT.Lattice.Report.Null.Marker
public import UniqueCFT.Lattice.Report.Null.Binomial
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! The marked matrix at a nonzero radial multiplier is invertible.
Both directions have their scalar exponential rate, with a polynomial
loss bounded by the length of the augmentation filtration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} {t : ℝ}

omit [FiniteDimensional ℝ V] in
private theorem injective_scalar (X : V →L[ℝ] V) (ht : 0 < t)
    (hx : (X - t • (1 : V →L[ℝ] V))^m = 0) : Function.Injective X := by
  have hz (z : V) (h : X z = 0) : z = 0 := by
    let Y := X - t • (1 : V →L[ℝ] V)
    have he : Y z = (-t) • z := by
      change X z - t • z = _
      rw [h,zero_sub,neg_smul]
    have hw (k : ℕ) : (Y^k) z = (-t)^k • z := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he,smul_smul,pow_succ]
    have h₀ := hw m
    unfold Y at h₀
    rw [hx,zero_apply,eq_comm,smul_eq_zero] at h₀
    exact h₀.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr ht.ne'))
  intro x y h
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,h,sub_self]))

theorem real_power_control (X : V →L[ℝ] V) (ht : 0 < t)
    (hx : (X - t • (1 : V →L[ℝ] V))^m = 0) :
    ∃ e : V ≃L[ℝ] V, (∀ x, e x = X x) ∧ ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ,
      ‖e.toContinuousLinearMap^k‖ ≤ D * (1+(k:ℝ))^m * t^k ∧
      ‖e.symm.toContinuousLinearMap^k‖ ≤ D * (1+(k:ℝ))^m * (t⁻¹)^k := by
  let e := (LinearEquiv.ofInjectiveEndo X.toLinearMap
    (injective_scalar X ht hx)).toContinuousLinearEquiv
  let Y := e.symm.toContinuousLinearMap
  have h₁ : X * Y = 1 := ContinuousLinearMap.ext e.apply_symm_apply
  have h₂ : Y * X = 1 := ContinuousLinearMap.ext e.symm_apply_apply
  have hy := inverse_power_zero ht hx h₁ h₂
  obtain ⟨C,hC,hc⟩ := scaled_power_bound ht hx
  obtain ⟨B,hB,hb⟩ := scaled_power_bound (inv_pos.mpr ht) hy
  refine ⟨e,fun _ => rfl,C+B+1,by positivity,fun k => ⟨(hc k).trans ?_,(hb k).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left hC).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity)) (by positivity)

variable {A : Type} [CommRing A] [Algebra ℝ A] [Module A V] [IsScalarTower ℝ A V]
    {B : Base A}

theorem power_control (C : V →ₗ[A] V) (ht : 0 < t)
    (hc : B.Small 1 (C - algebraMap ℝ A t • LinearMap.id)) :
    ∃ e : V ≃L[ℝ] V, (∀ x, e x = C x) ∧ ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ,
      ‖e.toContinuousLinearMap^k‖ ≤ D * (1+(k:ℝ))^B.order * t^k ∧
      ‖e.symm.toContinuousLinearMap^k‖ ≤ D * (1+(k:ℝ))^B.order * (t⁻¹)^k := by
  let X := (C.restrictScalars ℝ).toContinuousLinearMap
  let Y := X - t • (1 : V →L[ℝ] V)
  have hm (k : ℕ) (x : V) : (Y^k) x ∈ B.layer V k := by
    induction k with
    | zero => rw [Base.layer_zero]; exact Submodule.mem_top
    | succ k ih =>
      have he := hc.push ih
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,algebraMap_smul] at he
      rw [pow_succ',mul_apply_eq_comp]
      exact he
  have hz : Y^B.order = 0 := by
    ext x
    simpa only [Base.layer_order,Submodule.mem_bot,zero_apply] using hm B.order x
  exact real_power_control X ht hz

end UniqueCFT.Report.Null
end
