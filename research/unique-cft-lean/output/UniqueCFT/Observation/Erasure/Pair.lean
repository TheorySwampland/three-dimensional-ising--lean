module

public import UniqueCFT.Observation.MixtureConditional
public import UniqueCFT.Observation.MixtureLaw
public import UniqueCFT.Observation.Erasure.Transfer
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
A pair of posterior draws after a common external record. The finite state
spaces and the signals can differ. Tests on the pair may already include
an average over any further auxiliary randomness.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open MeasureTheory Real Filter UniqueCFT.Observation

open Mixture ProbabilityTheory
open scoped RealInnerProductSpace

variable {B Ω Ω' E : Type*} [MeasurableSpace B] [Fintype Ω] [Fintype Ω']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conditional laws and signals before the last block of data is read. -/
structure Experiment (B Ω Ω' E : Type*) [MeasurableSpace B] [Fintype Ω] [Fintype Ω'] where
  P : B → Ω → ℝ
  Q : B → Ω' → ℝ
  S : Ω → E
  T : Ω' → E
  mP : ∀ i, Measurable fun b => P b i
  mQ : ∀ j, Measurable fun b => Q b j
  hP : ∀ b i, 0 ≤ P b i
  hQ : ∀ b j, 0 ≤ Q b j
  sP : ∀ b, ∑ i, P b i = 1
  sQ : ∀ b, ∑ j, Q b j = 1

section Pair

variable (p : Ω → ℝ) (q : Ω' → ℝ) (W : Ω → Ω' → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)

include hp hp1 hq hq1

theorem pairMean_sq_le :
    pairMean p q W ^ 2 ≤ pairMean p q (fun i j => W i j ^ 2) := by
  have hs : (∑ z : Ω × Ω', p z.1 * q z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hq1, mul_one, hp1]
  have he := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (p := fun z : Ω × Ω' => W z.1 z.2)
    (fun z _ => mul_nonneg (hp z.1) (hq z.2)) hs (fun _ _ => Set.mem_univ _)
  simpa only [Fintype.sum_prod_type, smul_eq_mul, pairMean] using he

theorem pairMean_abs_le :
    |pairMean p q W| ≤ ∑ i, ∑ j, |W i j| := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_))
  have hp' := (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ i)).trans_eq hp1
  have hq' := (Finset.single_le_sum (fun k _ => hq k) (Finset.mem_univ j)).trans_eq hq1
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hp i) (hq j))]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (hp i) hq').trans hp')

end Pair

namespace Experiment

variable (A : Experiment B Ω Ω' E) (W : Ω → Ω' → ℝ)

/-- Test expectation conditional only on the external record. -/
def erased (b : B) : ℝ := pairMean (A.P b) (A.Q b) W

/-- Test expectation conditional also on the new common observation. -/
def full (z : B × E) : ℝ := replica (A.P z.1) (A.Q z.1) A.S A.T W z.2

/-- Product of the likelihoods of the two pinned models. -/
def model (z : B × E) : ℝ :=
  conditionalDensity A.P A.S z * conditionalDensity A.Q A.T z

/-- Overlap tilt of the two erased samples after integrating the new noise. -/
def tilt (z : B × Ω × Ω') : ℝ := exp ⟪A.S z.2.1, A.T z.2.2⟫

theorem model_pos (z : B × E) : 0 < A.model z :=
  mul_pos (density_pos _ _ (A.hP z.1) (A.sP z.1) z.2)
    (density_pos _ _ (A.hQ z.1) (A.sQ z.1) z.2)

theorem tilt_pos (z : B × Ω × Ω') : 0 < A.tilt z := exp_pos _

theorem full_nonneg (h : ∀ i j, 0 ≤ W i j) (z : B × E) : 0 ≤ A.full W z :=
  replica_nonneg _ _ _ _ W (A.hP z.1) (A.sP z.1) (A.hQ z.1) (A.sQ z.1) h z.2

theorem full_le_one (h : ∀ i j, W i j ≤ 1) (z : B × E) : A.full W z ≤ 1 :=
  replica_le_one _ _ _ _ W (A.hP z.1) (A.sP z.1) (A.hQ z.1) (A.sQ z.1) h z.2

theorem full_abs_le (z : B × E) : |A.full W z| ≤ ∑ i, ∑ j, |W i j| :=
  pairMean_abs_le _ _ W (posterior_nonneg _ _ (A.hP z.1) (A.sP z.1) z.2)
    (sum_posterior _ _ (A.hP z.1) (A.sP z.1) z.2)
    (posterior_nonneg _ _ (A.hQ z.1) (A.sQ z.1) z.2)
    (sum_posterior _ _ (A.hQ z.1) (A.sQ z.1) z.2)

theorem full_sq_le (z : B × E) : A.full W z ^ 2 ≤ A.full (fun i j => W i j ^ 2) z :=
  pairMean_sq_le _ _ W (posterior_nonneg _ _ (A.hP z.1) (A.sP z.1) z.2)
    (sum_posterior _ _ (A.hP z.1) (A.sP z.1) z.2)
    (posterior_nonneg _ _ (A.hQ z.1) (A.sQ z.1) z.2)
    (sum_posterior _ _ (A.hQ z.1) (A.sQ z.1) z.2)

end Experiment

end UniqueCFT.Erasure
end
