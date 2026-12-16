module

public import UniqueCFT.Observation.MixtureReplica
public import UniqueCFT.Observation.InverseMoment
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An amplified second moment controls the gradient energy of the
log likelihood. Jensen is used twice, first on two posterior replicas
and then to absorb an inverse power of the original likelihood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Gaussian Real
open scoped RealInnerProductSpace

/-- Signal amplitude sufficient to obtain both moments of order a. -/
def amplification (a : ℝ) : ℝ := √(1 + π ^ 2 / 8 * a * (a + 2))

theorem amplification_sq {a : ℝ} (ha : 0 < a) :
    amplification a ^ 2 = 1 + π ^ 2 / 8 * a * (a + 2) :=
  Real.sq_sqrt (by positivity)

theorem amplification_gt_one {a : ℝ} (ha : 0 < a) : 1 < amplification a := by
  rw [amplification, Real.lt_sqrt (by norm_num), one_pow]
  exact lt_add_of_pos_right _ (by positivity)

/-- The weights in this scalar interpolation are chosen to cancel the
logarithm of u. The quadratic exponential is at the rotation constant. -/
theorem energy_interpolation {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (g : ℝ) :
    (a + 2) * exp (π ^ 2 / 8 * a ^ 2 * g) ≤
      a * (u ^ 2 * exp (π ^ 2 / 8 * a * (a + 2) * g)) + 2 * u ^ (-a) := by
  let c := π ^ 2 / 8 * a * (a + 2)
  have hden : 0 < a + 2 := by positivity
  have hsum : a / (a + 2) + 2 / (a + 2) = 1 := by field_simp
  have h := convexOn_exp.2 (Set.mem_univ (log u + log u + c * g))
    (Set.mem_univ (log u * -a)) (by positivity) (by positivity) hsum
  simp only [smul_eq_mul] at h
  have he : a / (a + 2) * (log u + log u + c * g) + 2 / (a + 2) * (log u * -a) =
      π ^ 2 / 8 * a ^ 2 * g := by unfold c; field_simp; ring
  rw [he, exp_add, exp_add, exp_log hu, ← sq, ← rpow_def_of_pos hu] at h
  refine (mul_le_mul_of_nonneg_left h hden.le).trans_eq ?_
  unfold c
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [Fintype Ω]

/-- Jensen on the two posterior draws, without any independence
assumption on the coordinates of a signal. -/
theorem exp_norm_sum_sq_le (w : Ω → ℝ) (S : Ω → E)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (c : ℝ) :
    exp (c * ‖∑ i, w i • S i‖ ^ 2) ≤
      pairMean w w (fun i j => exp (c * ⟪S i, S j⟫)) := by
  let W := fun z : Ω × Ω => w z.1 * w z.2
  let X := fun z : Ω × Ω => c * ⟪S z.1, S z.2⟫
  have hw' : ∀ z ∈ Finset.univ, 0 ≤ W z := fun _ _ => mul_nonneg (hw _) (hw _)
  have h1' : ∑ z ∈ Finset.univ, W z = 1 := by
    simp only [W, Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul]
  have he : c * ‖∑ i, w i • S i‖ ^ 2 = ∑ z, W z • X z := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum, W, X, Fintype.sum_prod_type, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (S i)]; ring
  rw [he]
  refine (convexOn_exp.map_sum_le hw' h1' (fun z _ => Set.mem_univ (X z))).trans_eq ?_
  simp only [W, X, Fintype.sum_prod_type, smul_eq_mul, pairMean]

variable (p : Ω → ℝ) (S : Ω → E) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

theorem density_sq_exp_gradient_le (c : ℝ) (y : E) :
    density p S y ^ 2 * exp (c * ‖fderiv ℝ (log ∘ density p S) y‖ ^ 2) ≤
      weightedPair p p S S (fun i j => exp (c * ⟪S i, S j⟫)) y := by
  have hd := (density_pos p S hp h1 y).ne'
  rw [(hasFDerivAt_log_density p S y hd).fderiv, innerSL_apply_norm,
    ← density_mul_replica p p S S _ hp h1 hp h1, ← sq]
  exact mul_le_mul_of_nonneg_left
    (exp_norm_sum_sq_le _ S (posterior_nonneg p S hp h1 y) (sum_posterior p S hp h1 y) c)
    (sq_nonneg _)

theorem energy_le_weightedPair {a : ℝ} (ha : 0 < a) (y : E) :
    (a + 2) * energy a (log ∘ density p S) y ≤
      a * weightedPair p p S S
        (fun i j => exp (π ^ 2 / 8 * a * (a + 2) * ⟪S i, S j⟫)) y +
      2 * density p S y ^ (-a) :=
  (energy_interpolation ha (density_pos p S hp h1 y) _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (density_sq_exp_gradient_le p S hp h1 _ y) ha.le) _)

theorem norm_fderiv_log_density_le (y : E) :
    ‖fderiv ℝ (log ∘ density p S) y‖ ≤ ∑ i, ‖S i‖ := by
  have hd := (density_pos p S hp h1 y).ne'
  rw [(hasFDerivAt_log_density p S y hd).fderiv, innerSL_apply_norm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := posterior_nonneg p S hp h1 y
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h i)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)).trans_eq
      (sum_posterior p S hp h1 y))

end UniqueCFT.Observation.Mixture
end
