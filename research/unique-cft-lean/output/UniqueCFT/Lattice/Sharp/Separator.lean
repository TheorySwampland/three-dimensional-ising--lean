module

public import UniqueCFT.Lattice.Sharp.Posterior
public import UniqueCFT.Lattice.Sharp.Product

/-!
# A finite separator by noisy spin averages

For every pair of bounded tests the error has two contributions. The
first is the cost of the full posterior band. The second is the error
from retaining only the specified projection of the observations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open MeasureTheory ProbabilityTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing UniqueCFT.Observation

variable {D : Finset Site} {o : Site} {r R : ℕ} {A H : Finset ↥D}
    {L K : ℝ} {u v : (↥D → Bool) → ℝ}
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (a : ι → ↥D) {w : ι → E} {T : (↥D → Bool) → E}

theorem pairing_gap_le (hw : Signal.Orthogonal w) (hr : r < R)
    (ha : A ⊆ inside D o r) (hh : H ⊆ outside D o R)
    (hu : SpinLocal A u) (hv : SpinLocal H v) (hu' : ∀ σ, |u σ| ≤ 1) (hv' : ∀ σ, |v σ| ≤ 1)
    (hL : ∀ g : ↥D → ℝ, bandCost D o r R g ≤ L) :
    |(∑ σ, Gibbs.gridPrior D σ * u σ * v σ) -
      ∫ y, posteriorProduct (Gibbs.gridPrior D) (Signal.linear w (Gibbs.spin a)) u v y
        ∂stdGaussian E| ≤ Real.exp L * ∫ g, bandCost D o r R g ∂fieldLaw a w := by
  let p := Gibbs.gridPrior D
  let S := Signal.linear w (Gibbs.spin a)
  have hp := Gibbs.gridPrior_nonneg D
  have h1 := Gibbs.gridPrior_sum D
  have he : (∑ σ, Gibbs.gridPrior D σ * u σ * v σ) =
      ∫ y, Mixture.density (p * (u * v)) S y ∂stdGaussian E := by
    rw [Mixture.integral_density]
    simp only [Pi.mul_apply, p, mul_assoc]
  have h₁ := Mixture.integrable_density (p * (u * v)) S
  have h₂ := integrable_posteriorProduct hp h1 hu' hv' S
  rw [he, ← integral_sub h₁ h₂, integral_cost, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs
    ((integrable_cost a w hr hL).const_mul (Real.exp L)) ?_)
  intro y
  change |Mixture.density (p * (u * v)) S y - posteriorProduct p S u v y| ≤ _
  rw [weighted_covariance hp h1, abs_mul, abs_of_pos (Mixture.density_pos p S hp h1 y)]
  exact (mul_le_mul_of_nonneg_left (posterior_cov_le a w hw hr ha hh hu hv hu' hv' hL y)
    (Mixture.density_pos p S hp h1 y).le).trans_eq (mul_left_comm _ _ _)

theorem pairing_gap_projected (hw : Signal.Orthogonal w) (hr : r < R)
    (ha : A ⊆ inside D o r) (hh : H ⊆ outside D o R)
    (hu : SpinLocal A u) (hv : SpinLocal H v) (hu' : ∀ σ, |u σ| ≤ 1) (hv' : ∀ σ, |v σ| ≤ 1)
    (hL : ∀ g : ↥D → ℝ, bandCost D o r R g ≤ L)
    (ht : Projects (Signal.linear w (Gibbs.spin a)) T)
    (hK : RpowBound (stdGaussian E) (Mixture.density (Gibbs.gridPrior D)
      (fun σ => Real.sqrt 2 • Signal.linear w (Gibbs.spin a) σ)) 2 K) :
    |(∑ σ, Gibbs.gridPrior D σ * u σ * v σ) -
      ∫ y, posteriorProduct (Gibbs.gridPrior D) T u v y ∂stdGaussian E| ≤
        Real.exp L * (∫ g, bandCost D o r R g ∂fieldLaw a w) +
        3 * Real.sqrt (2 * Real.sqrt (overlapError (Gibbs.gridPrior D)
          (Signal.linear w (Gibbs.spin a)) T) * Real.sqrt K) :=
  (abs_sub_le _ _ _).trans (add_le_add (pairing_gap_le a hw hr ha hh hu hv hu' hv' hL)
    (posteriorProduct_projection (Gibbs.gridPrior_nonneg D) (Gibbs.gridPrior_sum D)
      hu' hv' ht hK))

end UniqueCFT.Sharp

end
