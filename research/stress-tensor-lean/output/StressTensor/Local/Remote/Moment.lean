module
public import StressTensor.Local.Remote.Test

/-! Uniform Gaussian moment costs independent of the dimension.  The
quadratic estimate is homogeneous in both slots and holds at zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {B : ℝ}

def wickCost (n : ℕ) : ℝ :=
  3^n * (Ward.gaussianCost (2*n) + Ward.gaussianCost (2*n) + 1)

theorem wickCost_nonneg (n : ℕ) : 0 ≤ wickCost n := by
  have := Ward.gaussianCost_nonneg (2*n)
  unfold wickCost
  positivity

theorem wick_unit_pointwise (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) (y : E) :
    |wick u v y| ^ n ≤ 3^n * (|⟪u,y⟫|^(2*n) + |⟪v,y⟫|^(2*n) + 1) := by
  have hi := abs_real_inner_le_norm u v
  rw [hu,hv,one_mul] at hi
  have hq : |⟪u,y⟫| * |⟪v,y⟫| ≤ |⟪u,y⟫|^2 + |⟪v,y⟫|^2 := by
    nlinarith [sq_nonneg (|⟪u,y⟫| - |⟪v,y⟫|)]
  have hm : |wick u v y| ≤ |⟪u,y⟫|^2 + |⟪v,y⟫|^2 + 1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ hi)
    rw [abs_mul]
    exact hq
  refine (pow_le_pow_left₀ (abs_nonneg _) hm n).trans ?_
  simpa only [← pow_mul, one_pow] using Ward.three_power
    (sq_nonneg |⟪u,y⟫|) (sq_nonneg |⟪v,y⟫|) zero_le_one n

theorem wick_smul (u v y : E) (a b : ℝ) :
    wick (a • u) (b • v) y = (a*b) * wick u v y := by
  simp only [wick,real_inner_smul_left,real_inner_smul_right]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem wick_unit (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {n : ℕ} (hn : 0 < n) :
    (∫ y, |wick u v y|^n ∂stdGaussian E) ≤ wickCost n := by
  have hu' := Ward.integrable_noise u (2*n)
  have hv' := Ward.integrable_noise v (2*n)
  have hsum : Integrable (fun y => |⟪u,y⟫|^(2*n) + |⟪v,y⟫|^(2*n)) (stdGaussian E) :=
    hu'.add hv'
  refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)
    (((hu'.add hv').add (integrable_const (1:ℝ))).const_mul (3^n))
    (.of_forall (wick_unit_pointwise hu hv n))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hsum (integrable_const _),
    integral_add hu' hv', Ward.noise_moment u _ (by positivity),
    Ward.noise_moment v _ (by positivity), integral_const, probReal_univ, one_smul, hu, hv,
    one_pow, one_mul]
  rfl

theorem wick_power (u v : E) {n : ℕ} (hn : 0 < n) :
    (∫ y, |wick u v y|^n ∂stdGaussian E) ≤ (‖u‖ * ‖v‖)^n * wickCost n := by
  by_cases hu : u = 0
  · simp [hu,wick,zero_pow hn.ne']
  by_cases hv : v = 0
  · simp [hv,wick,zero_pow hn.ne']
  have hu' := norm_ne_zero_iff.mpr hu
  have hv' := norm_ne_zero_iff.mpr hv
  let a := ‖u‖⁻¹ • u
  let b := ‖v‖⁻¹ • v
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hu']
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hv']
  have he (y : E) : |wick u v y|^n = (‖u‖ * ‖v‖)^n * |wick a b y|^n := by
    have e := wick_smul a b y ‖u‖ ‖v‖
    rw [show ‖u‖ • a = u from smul_inv_smul₀ hu' _,
      show ‖v‖ • b = v from smul_inv_smul₀ hv' _] at e
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ * ‖v‖), mul_pow]
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (wick_unit ha hb hn) (by positivity)

theorem wick_eighth (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    (∫ y, (wick u v y)^8 ∂stdGaussian E) ≤ (B*B)^8 * wickCost 8 := by
  have h := wick_power u v (n := 8) (by decide)
  simp only [Even.pow_abs (by decide : Even 8)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (wickCost_nonneg _))
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hu hv (norm_nonneg _)
    ((norm_nonneg _).trans hu)) _

omit [BorelSpace E] in
theorem cosine_eighth (hu : ‖u‖ ≤ B) :
    (∫ y, (cosine u y)^8 ∂stdGaussian E) ≤ Real.exp (B^2/2)^8 := by
  refine (integral_mono_of_nonneg (.of_forall fun y => Even.pow_nonneg (by decide : Even 8) _)
    (integrable_const (Real.exp (B^2/2)^8)) (.of_forall fun y => ?_)).trans_eq (by simp)
  rw [← Even.pow_abs (by decide : Even 8)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((cosine_bound _ _).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (by norm_num)))) _

end StressTensor.Local.Remote
end
