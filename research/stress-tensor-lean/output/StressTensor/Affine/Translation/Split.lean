module

public import StressTensor.Affine.Translation.Input
public import StressTensor.Affine.Translation.Chi

/-! The low-mode score is the exact integral over the model conditional
high report. The two spin priors need not be coupled after conditioning. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace

variable {Ω E B F : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F))

def join (y : B) (w : F) : E := L.symm (WithLp.toLp 2 (y,w))

@[simp] theorem split_join (y : B) (w : F) : Gaussian.split L (join L y w) = (y,w) := by
  simp [Gaussian.split, join]

@[simp] theorem join_split (x : E) :
    join L (Gaussian.split L x).1 (Gaussian.split L x).2 = x := by
  exact L.symm_apply_apply x

theorem inner_join (v x : E) (y : B) (w : F) :
    ⟪v, join L y w - x⟫ =
      ⟪(Gaussian.split L v).1, y - (Gaussian.split L x).1⟫ +
        ⟪(Gaussian.split L v).2, w - (Gaussian.split L x).2⟫ := by
  rw [inner_sub_right, Local.inner_split L, Local.inner_split L v x]
  simp only [Local.retained, split_join, inner_sub_right]
  ring

variable {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (S V : Ω → E)
include hp h1

theorem posterior_factor (y : B) (w : F) (i : Ω) :
    density (posterior p (exterior L S) y) (interiorSignal L S) w *
      posterior p S (join L y w) i =
    posterior p (exterior L S) y i * kernel (interiorSignal L S i) w := by
  have h := posterior_mul_density p S (join L y w)
    (density_pos p S hp h1 _).ne' i
  rw [density_factor L p S hp h1, split_join, kernel_split L, split_join] at h
  apply mul_left_cancel₀ (density_pos p (exterior L S) hp h1 y).ne'
  rw [← mul_assoc, mul_comm _ (posterior p S _ _), ← mul_assoc (density _ _ y)
      (posterior _ _ y _), mul_comm (density p (exterior L S) y) (posterior p (exterior L S) y i), posterior_mul_density _ _ _
      (density_pos p _ hp h1 _).ne', mul_assoc]
  exact h

theorem signed_factor (g : Ω → ℝ) (y : B) (w : F) :
    density (posterior p (exterior L S) y) (interiorSignal L S) w *
      mean p S g (join L y w) =
    density (posterior p (exterior L S) y * g) (interiorSignal L S) w := by
  rw [mean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, posterior_factor L hp h1 S, Pi.mul_apply, mul_right_comm]

omit hp h1
variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private theorem integrable_noise (u v : F) (c : ℝ) :
    Integrable (fun w => kernel u w * (c + ⟪v,w-u⟫)) (stdGaussian F) := by
  apply Local.integrable_shifted _ (fun w => c + ⟪v,w-u⟫) (by fun_prop)
  simp only [add_sub_cancel_right]
  exact (integrable_const c).add
    ((IsGaussian.memLp_dual (stdGaussian F) (innerSL ℝ v) 2 (by simp)).integrable
      (by norm_num))

private theorem integral_noise (u v : F) (c : ℝ) :
    (∫ w, kernel u w * (c + ⟪v,w-u⟫) ∂stdGaussian F) = c := by
  rw [integral_kernel_mul_test u (fun w => c + ⟪v,w-u⟫) (by fun_prop)]
  simp only [add_sub_cancel_right]
  have hi : Integrable (fun w => ⟪v,w⟫) (stdGaussian F) :=
    (IsGaussian.memLp_dual (stdGaussian F) (innerSL ℝ v) 2 (by simp)).integrable (by norm_num)
  have h0 : (∫ w, ⟪v,w⟫ ∂stdGaussian F) = 0 := integral_strongDual_stdGaussian (innerSL ℝ v)
  rw [integral_add (integrable_const _) hi, h0, integral_const, probReal_univ, one_smul, add_zero]

include hp h1 in
theorem score_projected (y : B) :
    let M := fun w => density (posterior p (exterior L S) y) (interiorSignal L S) w *
      Local.score p S V (join L y w)
    Integrable M (stdGaussian F) ∧
      (∫ w, M w ∂stdGaussian F) = Local.score p (exterior L S) (exterior L V) y := by
  let q := posterior p (exterior L S) y
  let u := interiorSignal L S
  let v := interiorSignal L V
  let c := fun i => ⟪exterior L V i, y - exterior L S i⟫
  let f (i : Ω) (w : F) := q i * (kernel (u i) w * (c i + ⟪v i, w-u i⟫))
  have h (w : F) : density q u w * Local.score p S V (join L y w) = ∑ i, f i w := by
    rw [Local.score, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, posterior_factor L hp h1 S, inner_join, mul_assoc]
    rfl
  have hi (i : Ω) : Integrable (f i) (stdGaussian F) :=
    (integrable_noise _ _ _).const_mul _
  change Integrable (fun w => density q u w * Local.score p S V (join L y w)) _ ∧
    (∫ w, density q u w * Local.score p S V (join L y w) ∂stdGaussian F) = _
  simp only [h]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (∫ w, f i w ∂stdGaussian F) = q i * c i by
    unfold f; rw [integral_const_mul, integral_noise]]

end StressTensor.Affine.Translation
end
