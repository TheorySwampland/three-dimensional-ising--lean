module

public import UniqueCFT.Observation.Overlap.Moment
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! Two replicas for the squared norm of finite spin averages. Each
coordinate carries its own window measure, which may be a restriction
of volume. The windows can overlap and the list may be empty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory

variable {m : ℕ} {X Ω : Type*} [MeasurableSpace X] [Fintype Ω]
    {κ : Fin m → Measure X} [∀ i, SigmaFinite (κ i)] {ξ : Ω → X → ℝ}

/-- A correlation with an optional accompanying observable A. -/
def weightedMoment (p A : Ω → ℝ) (ξ : Ω → X → ℝ) (x : Fin m → X) : ℝ :=
  ∑ s, p s * A s * ∏ i, ξ s (x i)

/-- Signed overlap of the two signals in a single window. -/
def windowProduct (κ : Measure X) (ξ : Ω → X → ℝ) (s t : Ω) : ℝ :=
  ∫ y, ξ s y * ξ t y ∂κ

/-- The square integral is computed by sampling two independent spins
in the same environment. -/
theorem integral_weightedMoment_sq (p A : Ω → ℝ)
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i)) :
    Integrable (fun x => weightedMoment p A ξ x ^ 2) (Measure.pi κ) ∧
    (∫ x, weightedMoment p A ξ x ^ 2 ∂Measure.pi κ) =
      ∑ s, ∑ t, p s * p t * (A s * A t * ∏ i, windowProduct (κ i) ξ s t) := by
  let f (s t : Ω) (x : Fin m → X) :=
    p s * p t * (A s * A t * ∏ i, (ξ s (x i) * ξ t (x i)))
  have hf (s t : Ω) : Integrable (f s t) (Measure.pi κ) := by
    have hi := Integrable.fintype_prod (μ := κ) (f := fun _ y => ξ s y * ξ t y)
      (fun i => hξ i s t)
    exact (hi.const_mul _).const_mul _
  have he : (fun x => weightedMoment p A ξ x ^ 2) = fun x => ∑ s, ∑ t, f s t x := by
    funext x
    rw [weightedMoment, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    unfold f
    rw [Finset.prod_mul_distrib]
    ring
  rw [he]
  have hs (s : Ω) := integrable_finsetSum Finset.univ (fun t _ => hf s t)
  refine ⟨integrable_finsetSum _ fun s _ => hs s, ?_⟩
  rw [integral_finsetSum _ fun s _ => hs s]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => hf s t]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold f windowProduct
  rw [integral_const_mul, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (μ := κ) (fun _ y => ξ s y * ξ t y)]

/-- The bounded accompanying observable costs only the square of its
supremum. This estimate retains the absolute values outside the single
window integrals, so cancellations in each signed overlap are preserved. -/
theorem integral_weightedMoment_sq_le {p A : Ω → ℝ} {a : ℝ}
    (hp : ∀ s, 0 ≤ p s) (hA : ∀ s, |A s| ≤ a)
    (hξ : ∀ i s t, Integrable (fun y => ξ s y * ξ t y) (κ i)) :
    (∫ x, weightedMoment p A ξ x ^ 2 ∂Measure.pi κ) ≤
      a ^ 2 * ∑ s, ∑ t, p s * p t * ∏ i, |windowProduct (κ i) ξ s t| := by
  rw [(integral_weightedMoment_sq p A hξ).2, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_left_comm (a ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp s) (hp t))
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, Finset.abs_prod, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hA s) (hA t) (abs_nonneg _) ((abs_nonneg _).trans (hA s)))
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)

end UniqueCFT.Overlap
end
