module

public import StressTensor.Affine.Translation.Tail

/-! Changing the high-mode conditional law. A weighted χ² bound follows
from the amplified overlap at a fixed exponent and an elementary scalar
interpolation. This saves a high-order Gaussian chaos estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture

private theorem change_cost {x y z w ε : ℝ}
    (he : 0 < ε) (hx : 0 < x) (hy : 0 < y) (hz : |z| ≤ x) (hw : |w| ≤ 1) :
    (z-w*y)^2 / x ≤
      ε⁻¹ * (2 * (z-w)^2 + 2 * (y-1)^2) + ε * (8*x^4 + 8*y^4 + x⁻¹^4) := by
  have hl : x⁻¹ ≤ ε⁻¹ + ε * (x⁻¹)^2 := by
    have h := mul_nonneg (inv_nonneg.mpr he.le) (sq_nonneg (1-ε*x⁻¹))
    rw [sub_sq, one_pow, mul_one, mul_add, mul_sub, mul_one, mul_pow,
      ← mul_assoc ε⁻¹ (ε ^ 2), show ε⁻¹ * ε ^ 2 = ε by field_simp,
      show ε⁻¹ * (2 * (ε * x⁻¹)) = 2 * x⁻¹ by field_simp] at h
    linarith only [h, inv_nonneg.mpr hx.le]
  have hd : (z-w*y)^2 ≤ 2 * (z-w)^2 + 2 * (y-1)^2 := by
    have h := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa using hw : |w| ≤ |(1:ℝ)|))
      (sq_nonneg (y-1))
    nlinarith only [h, sq_nonneg ((z-w) + w*(y-1))]
  have hm : |z-w*y| ≤ x+y := by
    have h : |w*y| ≤ y := by
      rw [abs_mul, abs_of_pos hy]
      exact mul_le_of_le_one_left hy.le hw
    exact (abs_sub _ _).trans (add_le_add hz h)
  have hs : (z-w*y)^2 ≤ 2 * (x^2 + y^2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at h
    linarith only [h, sq_nonneg (x-y)]
  have hf : (z-w*y)^2 * (x⁻¹)^2 ≤ 8*x^4 + 8*y^4 + x⁻¹^4 := by
    have h := pow_le_pow_left₀ (sq_nonneg _) hs 2
    nlinarith only [h, sq_nonneg (x^2-y^2), sq_nonneg ((z-w*y)^2 - x⁻¹^2),
      sq_nonneg (x^2), sq_nonneg (y^2), sq_nonneg (x⁻¹^2)]
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr he.le),
    mul_le_mul_of_nonneg_left hf he.le]

variable {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def chiCost (ε x y : ℝ) :=
  ε⁻¹ * (2*x + 2*y) + ε * (8*(1+x) + 8*(1+y) + (1+x))

def gap (p q : Ω → ℝ) (S T : Ω → F) (g : Ω → ℝ) (w : F) :=
  density (p*g) S w - mass p g * density q T w

theorem chi_bound {p q g : Ω → ℝ} {ε : ℝ} (he : 0 < ε)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (h2 : ∑ i, q i = 1)
    (S T : Ω → F) (hg : ∀ i, |g i| ≤ 1) :
    IntegralBound (stdGaussian F) (fun w => (gap p q S T g w)^2 / density p S w)
      (chiCost ε (excess p S) (excess q T)) := by
  have ht : IntegralBound (stdGaussian F) (fun w => (density q T w - 1)^2) (excess q T) := by
    simpa only [mass, Pi.one_apply, mul_one, h2] using
      centered_density_bound q T 1 hq (fun _ => by simp)
  have hs := centered_density_bound p S g hp hg
  obtain ⟨hp4,hp4'⟩ := excess_moments p S hp h1
  have hq4 := (excess_moments q T hq h2).1
  have a := ((hs.scale (by norm_num : (0:ℝ) ≤ 2)).add
    (ht.scale (by norm_num : (0:ℝ) ≤ 2))).scale (inv_nonneg.mpr he.le)
  have b := ((((IntegralBound.fourth hp4).scale (by norm_num : (0:ℝ) ≤ 8)).add
    ((IntegralBound.fourth hq4).scale (by norm_num : (0:ℝ) ≤ 8))).add
    (IntegralBound.inv_fourth hp4' (density_pos p S hp h1))).scale he.le
  refine (a.add b).mono ?_ (fun w => div_nonneg (sq_nonneg _) (density_pos p S hp h1 w).le)
    (fun w => change_cost he (density_pos p S hp h1 w) (density_pos q T hq h2 w)
      (abs_density p S g hg hp w) (abs_mass p g hg hp h1))
  exact (((continuous_density (p*g) S).measurable.sub
    ((continuous_density q T).measurable.const_mul _)).pow_const _).div
      (continuous_density p S).measurable

theorem chi_average {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ε a b : ℝ} {f g : X → ℝ}
    (he : 0 < ε) (hf : IntegralBound μ f a) (hg : IntegralBound μ g b) :
    IntegralBound μ (fun y => chiCost ε (f y) (g y)) (chiCost ε a b) := by
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have h₈ : (0:ℝ) ≤ 8 := by norm_num
  have F := (IntegralBound.constant μ 1).add hf
  have G := (IntegralBound.constant μ 1).add hg
  exact (((hf.scale h₂).add (hg.scale h₂)).scale (inv_nonneg.mpr he.le)).add
    ((((F.scale h₈).add (G.scale h₈)).add F).scale he.le)

end StressTensor.Affine.Translation
end
