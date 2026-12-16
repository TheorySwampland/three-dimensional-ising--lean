module

public import UniqueCFT.Observation.Gaussian
import Mathlib.Tactic.Ring

/-! Finite mixtures of Gaussian shifts. The two sets of states can be different.
The bilinear identities do not require a normalization or even a sign condition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Gaussian
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- Finite signal likelihood against standard Gaussian noise. -/
def density (p : Ω → ℝ) (S : Ω → E) (y : E) : ℝ :=
  ∑ i, p i * kernel (S i) y

/-- Weighted likelihood of two replicas at the same report. An auxiliary event
depending on the two states can be averaged over its extra randomness in `w`. -/
def weightedPair (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (w : Ω → Ω' → ℝ) (y : E) : ℝ :=
  ∑ i, ∑ j, (p i * q j * w i j) * (kernel (S i) y * kernel (T j) y)

/-- The bilinear form after integrating out the report. -/
def overlap (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E) : ℝ :=
  ∑ i, ∑ j, p i * q j * Real.exp ⟪S i, T j⟫

variable (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E)

theorem continuous_density : Continuous (density p S) := by
  unfold density
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_kernel (S i))

theorem density_pos (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) :
    0 < density p S y := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra! h
    exact one_pos.not_ge (h1 ▸ Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i))
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (kernel_pos _ _).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (kernel_pos _ _)⟩

theorem weightedPair_one (y : E) :
    weightedPair p q S T (fun _ _ => 1) y = density p S y * density q T y := by
  unfold weightedPair density
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem weightedPair_eq_density (w : Ω → Ω' → ℝ) :
    weightedPair p q S T w =
      density (fun ij : Ω × Ω' =>
        p ij.1 * q ij.2 * w ij.1 ij.2 * Real.exp ⟪S ij.1, T ij.2⟫)
        (fun ij => S ij.1 + T ij.2) := by
  funext y
  simp only [density, Fintype.sum_prod_type, weightedPair, kernel_mul, mul_assoc]

theorem overlap_comm : overlap p q S T = overlap q p T S := by
  unfold overlap
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [real_inner_comm, mul_comm (p i)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_density : Integrable (density p S) (stdGaussian E) :=
  integrable_finsetSum _ fun i _ => (integrable_kernel (S i)).const_mul (p i)

theorem integral_density : (∫ y, density p S y ∂stdGaussian E) = ∑ i, p i := by
  unfold density
  rw [integral_finsetSum _ (fun i _ => (integrable_kernel (S i)).const_mul (p i))]
  simp only [integral_const_mul, integral_kernel, mul_one]

theorem isDensity (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    IsDensity (stdGaussian E) (density p S) :=
  ⟨Filter.Eventually.of_forall (density_pos p S hp h1),
    integrable_density p S, (integral_density p S).trans h1⟩

theorem integrable_weightedPair (w : Ω → Ω' → ℝ) :
    Integrable (weightedPair p q S T w) (stdGaussian E) := by
  rw [weightedPair_eq_density]
  exact integrable_density _ _

theorem integral_weightedPair (w : Ω → Ω' → ℝ) :
    (∫ y, weightedPair p q S T w y ∂stdGaussian E) =
      ∑ i, ∑ j, p i * q j * w i j * Real.exp ⟪S i, T j⟫ := by
  rw [weightedPair_eq_density, integral_density, Fintype.sum_prod_type]

theorem integrable_density_mul :
    Integrable (fun y => density p S y * density q T y) (stdGaussian E) := by
  simp only [← weightedPair_one]
  exact integrable_weightedPair _ _ _ _ _

theorem integral_density_mul :
    (∫ y, density p S y * density q T y ∂stdGaussian E) = overlap p q S T := by
  simp only [← weightedPair_one, integral_weightedPair, mul_one, overlap]

/-- Setting the two amplitudes to `√r` and `±√r` yields the exponential
moments of the replica overlap used in the erasure argument. -/
theorem integral_density_mul_smul (s t : ℝ) :
    (∫ y, density p (fun i => s • S i) y * density q (fun j => t • T j) y ∂stdGaussian E) =
      ∑ i, ∑ j, p i * q j * Real.exp (s * t * ⟪S i, T j⟫) := by
  rw [integral_density_mul]
  simp only [overlap, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm t s]

theorem integrable_density_sq :
    Integrable (fun y => density p S y ^ 2) (stdGaussian E) := by
  simp only [sq]
  exact integrable_density_mul p p S S

theorem integral_density_sq :
    (∫ y, density p S y ^ 2 ∂stdGaussian E) = overlap p p S S := by
  simp only [sq, integral_density_mul]

theorem integrable_density_sub_sq :
    Integrable (fun y => (density p S y - density q T y) ^ 2) (stdGaussian E) := by
  simp only [sub_sq, mul_assoc]
  exact ((integrable_density_sq p S).sub
    ((integrable_density_mul p q S T).const_mul 2)).add (integrable_density_sq q T)

/-- Squared distance of two finite signal densities as a Gram expression. -/
theorem integral_density_sub_sq :
    (∫ y, (density p S y - density q T y) ^ 2 ∂stdGaussian E) =
      overlap p p S S - 2 * overlap p q S T + overlap q q T T := by
  simp only [sub_sq, mul_assoc]
  have h := (integrable_density_mul p q S T).const_mul 2
  rw [integral_add ((integrable_density_sq p S).sub' h) (integrable_density_sq q T),
    integral_sub (integrable_density_sq p S) h, integral_const_mul,
    integral_density_mul, integral_density_sq, integral_density_sq]

end UniqueCFT.Observation.Mixture
end
