module

public import StressTensor.Local.Update

/-! Adding an independent, unobserved standard Gaussian subspace
leaves the raw pairing and the score energy unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω E B F : Type*} [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S V : Ω → E) (g : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem update_zero (hS : ∀ i, interiorSignal L S i = 0) :
    update L p S g = 0 := by
  have hk (i y) : Gaussian.kernel (S i) y =
      Gaussian.kernel (exterior L S i) (retained L y) := by
    rw [Gaussian.kernel_split L]
    change _ * Gaussian.kernel (interiorSignal L S i) _ = _
    rw [hS, Gaussian.kernel_zero, mul_one]
    rfl
  funext y
  simp only [update, Function.comp_apply, Pi.sub_apply, mean, posterior, density,
    hk, sub_self, Pi.zero_apply]

include hp h1

theorem pairing_project (hS : ∀ i, interiorSignal L S i = 0) :
    pairing p S V g = pairing p (exterior L S) (exterior L V) g := by
  rw [← sub_eq_zero, pairing_change L p S V g hp h1, update_zero _ _ _ _ hS]
  simp only [Pi.zero_apply, mul_zero, integral_zero]

theorem score_energy_project (hS : ∀ i, interiorSignal L S i = 0)
    (hV : ∀ i, interiorSignal L V i = 0) {A : ℝ}
    (h : L2Bound (reportLaw p (exterior L S)) (score p (exterior L S) (exterior L V)) A) :
    L2Bound (reportLaw p S) (score p S V) A := by
  have hm : MeasurePreserving (retained L) (reportLaw p S) (reportLaw p (exterior L S)) :=
    measurePreserving_exterior L p S hp h1
  exact (h.comp hm).congr (Filter.Eventually.of_forall fun y =>
    (score_project L p S V hS hV y).symm)

/-- First split into full-precision signal and pure noise, then
recombine orthogonally into the older signal and the extra channel. -/
theorem change_two_splits (M : E ≃ₗᵢ[ℝ] WithLp 2 (B × F))
    (hS : ∀ i, interiorSignal L S i = 0)
    (hV : ∀ i, interiorSignal L V i = 0) {A ε : ℝ} {d : B → ℝ}
    (hs : L2Bound (reportLaw p (exterior L S)) (score p (exterior L S) (exterior L V)) A)
    (hd : L2Bound (reportLaw p (exterior M S)) d ε)
    (he : ∀ y, |update M p S g y| ≤ d (retained M y)) :
    |pairing p (exterior L S) (exterior L V) g - pairing p (exterior M S) (exterior M V) g| ≤
      A * ε := by
  rw [← pairing_project L p S V g hp h1 hS]
  exact pairing_change_le M p S V g hp h1
    (score_energy_project L p S V hp h1 hS hV hs)
    (update_l2_of_envelope M p S g hp h1 hd he)

end StressTensor.Local
end
