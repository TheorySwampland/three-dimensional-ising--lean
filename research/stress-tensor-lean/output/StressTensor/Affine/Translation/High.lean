module

public import StressTensor.Affine.Translation.Split

/-! The high-dimensional part of the score is tested against the
difference of two conditional laws. An elementary weighted square
estimate keeps the score norm under the actual law everywhere. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture

private theorem weighted_product {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) (u v : ℝ) :
    |u * v| ≤ ε * (r * v^2) + ε⁻¹ * (u^2/r) := by
  apply (mul_le_mul_iff_right₀ (mul_pos he hr)).mp
  rw [mul_add, show ε * r * (ε⁻¹ * (u^2/r)) = u^2 by field_simp,
    abs_mul]
  have hs := sq_nonneg (|u| - ε*r*|v|)
  rw [sub_sq, sq_abs, mul_pow (ε*r), sq_abs] at hs
  linarith only [hs, sq_nonneg (ε*r*v), sq_nonneg u]

variable {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {p q g : Ω → ℝ} {S T : Ω → F} {a : F → ℝ}

/-- The finite conditional high-mode change of law. The scalar multiplying
the model conditional density is the mass of the true weighted density. -/
theorem high_shift {ε η : ℝ} (he : 0 < ε) (hη : 0 < η)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (h2 : ∑ i, q i = 1)
    (hg : ∀ i, |g i| ≤ 1)
    (ha : Integrable (fun w => density (p*g) S w * a w) (stdGaussian F))
    (hb : Integrable (fun w => density q T w * a w) (stdGaussian F))
    (hc : Integrable (fun w => density p S w * a w ^ 2) (stdGaussian F)) :
    |∫ w, density (p*g) S w * a w ∂stdGaussian F| ≤
      |∫ w, density q T w * a w ∂stdGaussian F| +
      ε * (∫ w, density p S w * a w ^ 2 ∂stdGaussian F) +
      ε⁻¹ * chiCost η (excess p S) (excess q T) := by
  let X := ∫ w, density (p*g) S w * a w ∂stdGaussian F
  let Y := ∫ w, density q T w * a w ∂stdGaussian F
  have hd : |X - mass p g * Y| ≤
      ε * (∫ w, density p S w * a w ^ 2 ∂stdGaussian F) +
      ε⁻¹ * chiCost η (excess p S) (excess q T) := by
    have hχ := chi_bound hη hp h1 hq h2 S T hg
    have hσ : IntegralBound (stdGaussian F) (fun w => density p S w * a w ^ 2)
        (∫ w, density p S w * a w ^ 2 ∂stdGaussian F) := ⟨hc, le_rfl⟩
    have h := (hσ.scale he.le).add (hχ.scale (inv_nonneg.mpr he.le))
    unfold X Y
    rw [← integral_const_mul, ← integral_sub ha (hb.const_mul _)]
    apply (abs_integral_le_integral_abs).trans
    refine (h.mono' (ha.sub (hb.const_mul _)).abs ?_).le
    intro w
    change |density (p*g) S w * a w - mass p g * (density q T w * a w)| ≤ _
    rw [← mul_assoc, ← sub_mul]
    exact weighted_product he (density_pos p S hp h1 w) (gap p q S T g w) (a w)
  have hm : |mass p g * Y| ≤ |Y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_mass p g hg hp h1)
  have ht : |X| ≤ |X - mass p g * Y| + |mass p g * Y| := by
    simpa only [sub_add_cancel] using abs_add_le (X - mass p g * Y) (mass p g * Y)
  change |X| ≤ |Y| + _ + _
  linarith only [ht, hm, hd]

end StressTensor.Affine.Translation
end
