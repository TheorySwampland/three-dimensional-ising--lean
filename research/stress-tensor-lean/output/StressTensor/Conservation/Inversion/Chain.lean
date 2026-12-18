module

public import StressTensor.Conservation.Inversion.Frame

/-! The polynomial row indexed by i is the inverse differential applied
to the i-th coordinate vector. This cancels the frame on the derivative
index when the other tensor field is differentiated through inversion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Inversion

open QFTInfra.Foundation UniqueCFT

variable {x : Point 2}

theorem differentiable_inv (hx : x ≠ 0) : DifferentiableAt ℝ Kelvin.inv x :=
  (Kelvin.inv_smooth hx).differentiableAt (by simp)

theorem radial_inverse (x : Point 2) : sqLength x • Kelvin.inv x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Kelvin.inv, radius_sq, smul_inv_smul₀ (sqLength_pos hx).ne']

theorem derivative_row (hx : x ≠ 0) (i : Fin 3) :
    fderiv ℝ Kelvin.inv x (row x i) = basis i := by
  have h := congrArg (fun f : Point 2 → Point 2 => fderiv ℝ f x) (funext radial_inverse)
  change fderiv ℝ (fun z => sqLength z • Kelvin.inv z) x = fderiv ℝ id x at h
  rw [fderiv_fun_smul (differentiable_sq x) (differentiable_inv hx), fderiv_id] at h
  have hd := DFunLike.congr_fun h (row x i)
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    derivative_sq, row_radial, ContinuousLinearMap.id_apply] at hd
  have he : (2 * (-sqLength x * x i)) • Kelvin.inv x = -((2 * x i) • x) := by
    rw [show 2 * (-sqLength x * x i) = -(2 * x i * sqLength x) by ring,
      neg_smul, ← smul_smul, radial_inverse]
  rw [he, ← sub_eq_add_neg] at hd
  apply smul_right_injective (Point 2) (sqLength_pos hx).ne'
  exact sub_left_inj.mp (hd.trans (row_eq x i))

theorem row_as_sum (x : Point 2) (i : Fin 3) :
    (∑ d, frame x i d • basis d) = row x i := by
  funext j
  simp [Finset.sum_apply, basis_apply, delta, row]

theorem chain (hx : x ≠ 0) {g : Point 2 → ℝ}
    (hg : DifferentiableAt ℝ g (Kelvin.inv x)) (i : Fin 3) :
    (∑ d, frame x i d * slope x d (fun u => g (Kelvin.inv u))) =
      slope (Kelvin.inv x) i g := by
  have hsum : (∑ d, frame x i d * slope x d (fun u => g (Kelvin.inv u))) =
      fderiv ℝ (g ∘ Kelvin.inv) x (row x i) := by
    rw [← row_as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hsum, fderiv_comp x hg (differentiable_inv hx), ContinuousLinearMap.comp_apply,
    derivative_row hx, slope]

end StressTensor.Conservation.Inversion
end
