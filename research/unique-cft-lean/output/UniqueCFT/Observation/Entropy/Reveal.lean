module

public import UniqueCFT.Observation.Entropy.LogPower
public import UniqueCFT.Observation.MixtureFactor
import Mathlib.Algebra.BigOperators.Fin

/-! Sequentially reveal fresh orthogonal pieces of a finite Gaussian
observation. At each step the model in the other coordinates stays
fixed, while the new coordinates initially carry pure noise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [Fintype Ω] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Step

variable {B F : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pure noise in the fresh coordinates makes the old density exactly
the marginal density on the previously active signal. -/
theorem density_eq_exterior_of_zero (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F))
    (p : Ω → ℝ) (S : Ω → E) (hz : ∀ j, interiorSignal L S j = 0) (y : E) :
    density p S y = density p (exterior L S) (Gaussian.split L y).1 := by
  unfold density
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (Gaussian.split L (S j)).2 = 0 := hz j
  rw [Gaussian.kernel_split L, he]
  simp [Gaussian.kernel, exterior]

/-- Adding a fresh piece multiplies the density by its posterior
conditional likelihood. -/
theorem density_reveal (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F))
    (p : Ω → ℝ) (S T : Ω → E) (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hz : ∀ j, interiorSignal L S j = 0) (he : exterior L T = exterior L S) (y : E) :
    density p T y = density p S y * interiorDensity L p T (Gaussian.split L y) := by
  rw [density_factor L p T hp hp1, he, density_eq_exterior_of_zero L p S hz]

end Step

variable {n : ℕ} {B F : Fin n → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (L : ∀ i, E ≃ₗᵢ[ℝ] WithLp 2 (B i × F i))
  (p : Ω → ℝ) (S : Fin (n + 1) → Ω → E)
  (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
  (h₀ : ∀ j, S 0 j = 0)
  (hz : ∀ i j, interiorSignal (L i) (S i.castSucc) j = 0)
  (he : ∀ i, exterior (L i) (S i.succ) = exterior (L i) (S i.castSucc))

include hp hp1 h₀ hz he

/-- Factor the full mixture density into one conditional density per
piece. No ordering restriction beyond freshness of the added signal. -/
theorem density_eq_prod_interior (y : E) :
    density p (S (Fin.last n)) y =
      ∏ i : Fin n, interiorDensity (L i) p (S i.succ) (Gaussian.split (L i) y) := by
  let d := fun i => density p (S i) y
  have hd : d 0 = 1 := by simp [d, density, h₀, Gaussian.kernel, hp1]
  have hstep (i : Fin n) :
      d i.succ = d i.castSucc * interiorDensity (L i) p (S i.succ) (Gaussian.split (L i) y) :=
    density_reveal (L i) p _ _ hp hp1 (hz i) (he i) y
  have hprod := (Fin.prod_univ_castSucc d).symm.trans (Fin.prod_univ_succ d)
  simp only [hstep, hd, one_mul, Finset.prod_mul_distrib] at hprod
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (density_pos p (S i.castSucc) hp hp1 y).ne') hprod

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]

/-- Pure-noise log moments of the full mixture. The bound depends on
the fixed piece count and the first inverse moment per piece. -/
theorem log_moment_of_reveals {K : ℝ} (m : ℕ)
    (hi : ∀ i, RpowBound ((stdGaussian (B i)).prod (stdGaussian (F i)))
      (interiorDensity (L i) p (S i.succ)) (-1) K) :
    AbsMomentBound (stdGaussian E) (fun y => Real.log (density p (S (Fin.last n)) y))
      (m + 1) ((n : ℝ) ^ (m + 1) * ((m + 1).factorial * (1 + K))) := by
  have hc := AbsMomentBound.log_of_factors (f := density p (S (Fin.last n))) Finset.univ m
    (T := fun i => Gaussian.split (L i))
    (u := fun i => interiorDensity (L i) p (S i.succ))
    (fun i _ => Gaussian.measurePreserving_split (L i))
    (fun i _ => isDensity_interiorDensity (L i) p _ hp hp1 _)
    (fun i _ => hi i)
    (Filter.Eventually.of_forall (density_eq_prod_interior L p S hp hp1 h₀ hz he))
  simpa only [Finset.card_univ, Fintype.card_fin] using hc

end UniqueCFT.Observation.Mixture
end
