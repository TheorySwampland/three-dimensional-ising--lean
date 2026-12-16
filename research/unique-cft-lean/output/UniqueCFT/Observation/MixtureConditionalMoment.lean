module

public import UniqueCFT.Observation.MixtureMoment
public import UniqueCFT.Observation.MixtureConditional
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Conditional version of the moment identity. The exterior law is the
same on both sides but the two conditional spin laws can differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {Ω Ω' ι : Type*}
  [Fintype Ω] [Fintype Ω'] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared distance of conditional tensors, averaged over the exterior law. -/
def conditionalMomentDistanceSq (ρ : Measure X) (p : X → Ω → ℝ) (q : X → Ω' → ℝ)
    (S : Ω → E) (T : Ω' → E) (b : OrthonormalBasis ι ℝ E) (n : ℕ) : ℝ :=
  ∫ x, momentDistanceSq (p x) (q x) S T b n ∂ρ

variable (ρ : Measure X) (p : X → Ω → ℝ) (q : X → Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
  (b : OrthonormalBasis ι ℝ E)
  (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
  (hp1 : ∀ x, ∑ i, p x i = 1)
  (mq : ∀ j, Measurable fun x => q x j) (hq : ∀ x j, 0 ≤ q x j)
  (hq1 : ∀ x, ∑ j, q x j = 1)

theorem conditionalMomentDistanceSq_nonneg (n : ℕ) :
    0 ≤ conditionalMomentDistanceSq ρ p q S T b n :=
  integral_nonneg fun _ => momentDistanceSq_nonneg _ _ _ _ _ _

include mp mq in
theorem measurable_momentDistanceSq (n : ℕ) :
    Measurable fun x => momentDistanceSq (p x) (q x) S T b n := by
  unfold momentDistanceSq moment
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure ρ]
include mp hp hp1 mq hq hq1

theorem hasSum_conditionalMomentDistanceSq :
    HasSum (fun n => conditionalMomentDistanceSq ρ p q S T b n / n.factorial)
      (∫ z, (conditionalDensity p S z - conditionalDensity q T z) ^ 2
        ∂ρ.prod (stdGaussian E)) := by
  let A := fun (n : ℕ) (x : X) => momentDistanceSq (p x) (q x) S T b n / n.factorial
  let D := fun x => ∫ y, (density (p x) S y - density (q x) T y) ^ 2 ∂stdGaussian E
  have hsum (x : X) : HasSum (fun n => A n x) (D x) :=
    hasSum_momentDistanceSq (p x) (q x) S T b
  have hi := integrable_conditionalDensity_sub_sq ρ p q S T mp hp hp1 mq hq hq1
  have hd : Integrable D ρ := hi.integral_prod_left
  have hm (n : ℕ) : AEStronglyMeasurable (A n) ρ :=
    ((measurable_momentDistanceSq p q S T b mp mq n).div_const _).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂ρ, ‖A n x‖ ≤ A n x := by
    refine Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg ?_).le
    exact div_nonneg (momentDistanceSq_nonneg _ _ _ _ _ _) (Nat.cast_nonneg _)
  have hs : Integrable (fun x => ∑' n, A n x) ρ :=
    hd.congr (Filter.Eventually.of_forall fun x => (hsum x).tsum_eq.symm)
  rw [integral_prod _ hi]
  refine (hasSum_integral_of_dominated_convergence A hm hbound
    (Filter.Eventually.of_forall fun x => (hsum x).summable) hs
      (Filter.Eventually.of_forall hsum)).congr_fun fun n => ?_
  simp only [A, integral_div, conditionalMomentDistanceSq]

/-- An order-by-order majorant suffices. The factorial is kept on the
right so callers can supply bounds on raw tensor norms. -/
theorem integral_conditionalDensity_sub_sq_le {a : ℕ → ℝ} {D : ℝ}
    (ha : HasSum a (D ^ 2))
    (h : ∀ n, conditionalMomentDistanceSq ρ p q S T b n ≤ a n * n.factorial) :
    (∫ z, (conditionalDensity p S z - conditionalDensity q T z) ^ 2
      ∂ρ.prod (stdGaussian E)) ≤ D ^ 2 := by
  refine hasSum_le (fun n => ?_)
    (hasSum_conditionalMomentDistanceSq ρ p q S T b mp hp hp1 mq hq hq1) ha
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr (h n)

end UniqueCFT.Observation.Mixture
end
