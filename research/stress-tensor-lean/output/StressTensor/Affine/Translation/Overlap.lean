module

public import StressTensor.Affine.Translation.Bound

/-! An exponential overlap excess bounds simultaneously the discrepancy
of every signed high-mode density from its total mass and the low powers
of the density and its reciprocal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The order of the amplified second moment used below. -/
def order := (amplification 4) ^ 2

theorem order_one : 1 ≤ order :=
  one_le_pow₀ (amplification_gt_one (by norm_num : (0:ℝ) < 4)).le

def excess (p : Ω → ℝ) (S : Ω → E) : ℝ :=
  ∑ i, ∑ j, p i * p j * (Real.exp (order * |⟪S i,S j⟫|) - 1)

def mass (p g : Ω → ℝ) := ∑ i, p i * g i

variable (p : Ω → ℝ) (S : Ω → E) (g : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

private theorem exponential_abs (x : ℝ) :
    |Real.exp x - 1| ≤ Real.exp (order * |x|) - 1 := by
  refine le_trans (b := Real.exp |x| - 1) ?_
    (sub_le_sub (Real.exp_le_exp.mpr
      (le_mul_of_one_le_left (abs_nonneg x) order_one)) le_rfl)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx))]
  rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
  have h := Real.add_one_le_exp x
  have h' := Real.add_one_le_exp (-x)
  linarith

theorem abs_mass (hg : ∀ i, |g i| ≤ 1) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    |mass p g| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans_eq h1)
  intro i _
  rw [abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_of_le_one_right (hp i) (hg i)

theorem abs_density (hg : ∀ i, |g i| ≤ 1) (hp : ∀ i, 0 ≤ p i) (y : E) :
    |density (p * g) S y| ≤ density p S y := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [abs_mul, Pi.mul_apply, abs_of_nonneg (hp i), abs_of_pos (kernel_pos _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp i) (hg i))
    (kernel_pos _ _).le

include hp in
theorem overlap_diff (hg : ∀ i, |g i| ≤ 1) :
    overlap (p*g) (p*g) S S - mass p g ^ 2 ≤ excess p S := by
  rw [mass, sq, Finset.sum_mul_sum]
  simp only [overlap, excess, Pi.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [show p i * g i * (p j * g j) * Real.exp ⟪S i, S j⟫ - p i * g i * (p j * g j) =
    p i * p j * (g i * g j * (Real.exp ⟪S i,S j⟫ - 1)) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp _) (hp _))
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (hg j)).trans (hg i))).trans (exponential_abs _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

include hp in
theorem centered_density_bound (hg : ∀ i, |g i| ≤ 1) :
    IntegralBound (stdGaussian E) (fun y => (density (p*g) S y - mass p g)^2)
      (excess p S) := by
  have hd := integrable_density (p*g) S
  have hd2 := integrable_density_sq (p*g) S
  have he (y : E) : (density (p*g) S y - mass p g)^2 =
      density (p*g) S y ^ 2 - density (p*g) S y * (2 * mass p g) + mass p g ^ 2 := by ring
  simp only [he]
  refine ⟨(hd2.sub' (hd.mul_const _)).add (integrable_const _), ?_⟩
  rw [integral_add (hd2.sub' (hd.mul_const _)) (integrable_const _),
    integral_sub hd2 (hd.mul_const _), integral_density_sq, integral_mul_const,
    integral_density, integral_const, probReal_univ, one_smul]
  convert overlap_diff p S g hp hg using 1
  simp only [Pi.mul_apply, mass]
  ring

include hp h1 in
theorem excess_moments :
    RpowBound (stdGaussian E) (density p S) 4 (1 + excess p S) ∧
    RpowBound (stdGaussian E) (density p S) (-4) (1 + excess p S) := by
  apply rpowBound_of_amplified p S hp h1 (by norm_num)
  constructor
  · simp only [Real.rpow_two]
    exact integrable_density_sq _ _
  simp only [Real.rpow_two, sq (density _ _ _)]
  rw [integral_density_mul_smul]
  have ht : ∑ i, ∑ j, p i * p j = 1 := by
    simp only [← Finset.mul_sum, h1, mul_one]
  rw [← ht, excess, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_sub, mul_one, add_sub_cancel, ← sq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))) (mul_nonneg (hp i) (hp j))

end StressTensor.Affine.Translation
end
