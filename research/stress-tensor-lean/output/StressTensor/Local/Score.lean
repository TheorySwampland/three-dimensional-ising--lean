module

public import UniqueCFT.Observation.MixturePosterior
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! An observation score varies the **model signal**, keeping the reported
value fixed. The response is the posterior mean of the Gaussian score. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Score for a signal displacement at fixed report, in whitened coordinates. -/
def score (p : Ω → ℝ) (S V : Ω → E) (y : E) : ℝ :=
  ∑ i, posterior p S y i * ⟪V i, y - S i⟫

variable (p : Ω → ℝ) (S V U : Ω → E)

@[simp] theorem score_zero (y : E) : score p S 0 y = 0 := by simp [score]

theorem score_add (y : E) : score p S (V + U) y = score p S V y + score p S U y := by
  simp only [score, Pi.add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem score_sub (y : E) : score p S (V - U) y = score p S V y - score p S U y := by
  simp only [score, Pi.sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

theorem score_smul (t : ℝ) (y : E) : score p S (t • V) y = t * score p S V y := by
  simp only [score, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- No boundedness assumptions are needed for the pointwise linearity. -/
def response (p : Ω → ℝ) (S : Ω → E) : (Ω → E) →ₗ[ℝ] E → ℝ where
  toFun := score p S
  map_add' U V := funext (score_add p S U V)
  map_smul' c V := funext (score_smul p S V c)

theorem kernel_derivative {s : ℝ → E} {v : E} {t : ℝ} (hs : HasDerivAt s v t) (y : E) :
    HasDerivAt (fun r => kernel (s r) y) (kernel (s t) y * ⟪v, y - s t⟫) t := by
  have h := ((hs.inner ℝ (hasDerivAt_const t y)).sub (hs.norm_sq.div_const 2)).exp
  rw [inner_zero_right, zero_add, real_inner_comm v (s t),
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← inner_sub_right] at h
  exact h

/-- The product with the observed density removes all posterior denominators. -/
theorem weighted_score (y : E) (hy : density p S y ≠ 0) :
    density p S y * score p S V y = ∑ i, p i * (kernel (S i) y * ⟪V i, y - S i⟫) := by
  rw [score, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm (density p S y), posterior_mul_density p S y hy, mul_assoc]

variable (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

theorem density_derivative {s : ℝ → Ω → E} {t : ℝ} (hs : ∀ i, HasDerivAt (fun r => s r i) (V i) t)
    (y : E) : HasDerivAt (fun r => density p (s r) y) (density p (s t) y * score p (s t) V y) t := by
  rw [weighted_score _ _ _ _ (density_pos p _ hp h1 _).ne']
  exact HasDerivAt.fun_sum fun i _ => (kernel_derivative (hs i) y).const_mul (p i)

/-- Every differentiable path with this tangent gives the same score. -/
theorem log_derivative {s : ℝ → Ω → E} {t : ℝ} (hs : ∀ i, HasDerivAt (fun r => s r i) (V i) t)
    (y : E) : HasDerivAt (fun r => Real.log (density p (s r) y)) (score p (s t) V y) t := by
  have hd := (density_pos p (s t) hp h1 y).ne'
  have h := (density_derivative p V hp h1 hs y).log hd
  rwa [mul_div_cancel_left₀ _ hd] at h

theorem hasDerivAt_score (y : E) :
    HasDerivAt (fun r : ℝ => Real.log (density p (S + r • V) y)) (score p S V y) 0 := by
  have ht (i : Ω) : HasDerivAt (fun r : ℝ => (S + r • V) i) (V i) 0 := by
    simpa only [id_eq, one_smul, Pi.add_apply, Pi.smul_apply] using ((hasDerivAt_id (0 : ℝ)).smul_const (V i)).const_add (S i)
  simpa only [zero_smul, add_zero] using
    log_derivative p V hp h1 (s := fun r => S + r • V) ht y

theorem continuous_score : Continuous (score p S V) := by
  unfold score posterior
  apply continuous_finsetSum
  intro i _
  exact ((continuous_const.mul (continuous_kernel (S i))).div (continuous_density p S)
    (fun y => (density_pos p S hp h1 y).ne')).mul
      (continuous_const.inner (continuous_id.sub continuous_const))

end StressTensor.Local
end
