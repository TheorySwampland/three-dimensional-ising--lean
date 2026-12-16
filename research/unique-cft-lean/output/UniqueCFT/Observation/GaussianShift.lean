module

public import UniqueCFT.Observation.Gaussian
public import UniqueCFT.Observation.FiniteDifference.Covariance

/-! The likelihood really is the density of translated standard Gaussian
noise. The proof uses the real moment generating functions of all projections
and uniqueness of the characteristic function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem mgf_inner_densityMeasure (v w : E) (t : ℝ) :
    mgf (fun y => ⟪w, y⟫) (densityMeasure (stdGaussian E) (kernel v)) t =
      Real.exp (‖w‖ ^ 2 * t ^ 2 / 2) * Real.exp (t * ⟪w, v⟫) := by
  have h (y : E) : kernel v y * Real.exp (t * ⟪w, y⟫) =
      (kernel v y * kernel (t • w) y) * Real.exp (t ^ 2 * ‖w‖ ^ 2 / 2) := by
    rw [kernel_smul, Real.exp_sub, mul_assoc, div_mul_cancel₀ _ (Real.exp_pos _).ne']
  rw [mgf, (isDensity_kernel v).integral_densityMeasure, expectation]
  simp only [h]
  rw [integral_mul_const, integral_kernel_mul, real_inner_smul_right, real_inner_comm w,
    mul_comm (t ^ 2), mul_comm]

theorem mgf_inner_shift (v w : E) (t : ℝ) :
    mgf (fun y => ⟪w, y⟫) ((stdGaussian E).map (fun y => y + v)) t =
      Real.exp (‖w‖ ^ 2 * t ^ 2 / 2) * Real.exp (t * ⟪w, v⟫) := by
  rw [mgf, integral_map (by fun_prop) (by fun_prop)]
  simp only [inner_add_right, mul_add, Real.exp_add]
  rw [integral_mul_const, ← mgf_inner]
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem charFun_eq_complexMGF (μ : Measure E) (w : E) :
    charFun μ w = complexMGF (fun y => ⟪w, y⟫) μ Complex.I := by
  simp only [charFun_apply, complexMGF, real_inner_comm w, mul_comm Complex.I]

/-- Translation formula in the observation space, valid also for the
zero-dimensional space. -/
theorem map_add_eq_densityMeasure (v : E) :
    (stdGaussian E).map (fun y => y + v) = densityMeasure (stdGaussian E) (kernel v) := by
  have := FiniteDimensional.completeSpace ℝ E
  have := (isDensity_kernel v).isProbabilityMeasure
  symm
  apply Measure.ext_of_charFun
  funext w
  have h : mgf (fun y => ⟪w, y⟫) (densityMeasure (stdGaussian E) (kernel v)) =
      mgf (fun y => ⟪w, y⟫) ((stdGaussian E).map (fun y => y + v)) :=
    funext fun t => (mgf_inner_densityMeasure v w t).trans (mgf_inner_shift v w t).symm
  have hall : integrableExpSet (fun y => ⟪w, y⟫)
      (densityMeasure (stdGaussian E) (kernel v)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun y => Real.exp (t * ⟪w, y⟫)) _
    rw [← mgf_pos_iff, mgf_inner_densityMeasure]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [charFun_eq_complexMGF, charFun_eq_complexMGF]
  exact eqOn_complexMGF_of_mgf h (show Complex.I.re ∈ interior _ by simp [hall])

/-- Integrate an observable against the shifted noise by weighting pure
noise. No extra bound on the observable is needed for this identity. -/
theorem integral_kernel_mul_test (v : E) (F : E → ℝ) (hF : Measurable F) :
    (∫ y, kernel v y * F y ∂stdGaussian E) = ∫ y, F (y + v) ∂stdGaussian E := by
  change expectation (stdGaussian E) (kernel v) F = _
  rw [← (isDensity_kernel v).integral_densityMeasure, ← map_add_eq_densityMeasure,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

end UniqueCFT.Observation.Gaussian
end
