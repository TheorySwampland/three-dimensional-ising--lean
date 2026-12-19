module

public import StressTensor.IsingIII.Collision.Expansion.Limit

/-! The scaled charge and its first surviving term are fixed real
linear contractions of the derivative tensor at each scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Expansion

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {L : Space [×m]→L[ℝ] ℝ} {F : ℝ → Space [×m]→L[ℝ] ℝ}

/-- Evaluation of a real tensor viewed as a complex number. -/
def evaluate (v : Fin m → Space) : (Space [×m]→L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space) ℝ v)

/-- The full pulled-back operator on an m-linear form. -/
def total (m : ℕ) (t : ℝ) : (Space [×m]→L[ℝ] ℝ) →L[ℝ] ℂ :=
  ∑ I : Fin m → Fin 3, (∏ i, null (I i)) •
    ∑ j : Fin 4, evaluate (fun i => direction t j (I i))

/-- Its first coefficient, without the factor of two from the pair. -/
def first (m : ℕ) : (Space [×m]→L[ℝ] ℝ) →L[ℝ] ℂ :=
  ∑ I : Fin m → Fin 3, (∏ i, null (I i)) •
    ∑ s : Fin m, evaluate (Function.update (fun i => axis 1 (I i)) s (axis 0 (I s)))

theorem total_apply (t : ℝ) (L : Space [×m]→L[ℝ] ℝ) :
    total m t L = ∑ I : Fin m → Fin 3, (∏ i, null (I i)) *
      ∑ j : Fin 4, (L (fun i => direction t j (I i)) : ℂ) := by
  simp only [total, evaluate, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, Complex.ofRealCLM_apply]

theorem first_apply (L : Space [×m]→L[ℝ] ℝ) :
    first m L = ∑ I : Fin m → Fin 3, (∏ i, null (I i)) *
      ∑ s : Fin m, (L (Function.update (fun i => axis 1 (I i)) s (axis 0 (I s))) : ℂ) := by
  simp only [first, evaluate, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, Complex.ofRealCLM_apply]

theorem total_derivative (m : ℕ) (t : ℝ) (f : Space → ℝ) (x : Space) :
    total m t (iteratedFDeriv ℝ m f x) = charge m t f x := by
  simp only [total_apply, charge, EvenOrder.jet, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem first_derivative (m : ℕ) (f : Space → ℝ) (x : Space) :
    first m (iteratedFDeriv ℝ m f x) = leading m f x := first_apply _

theorem tendsto_total (ho : Odd m) (hm : 2 ≤ m)
    (h : ∀ v, Tendsto (fun t => F t v) (𝓝[>] 0) (𝓝 (L v))) :
    Tendsto (fun t => total m t (F t) / (t : ℂ)) (𝓝[>] 0) (𝓝 (2 * first m L)) := by
  simp only [total_apply, first_apply, Finset.sum_div]
  rw [Finset.mul_sum]
  apply tendsto_finsetSum
  intro I _
  have hp := (tendsto_word ho hm h I).ofReal.const_mul (∏ i, null (I i))
  simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← mul_div_assoc, mul_left_comm (∏ i, null (I i)) (2 : ℂ)] using hp

end StressTensor.IsingIII.Collision.Expansion
end
