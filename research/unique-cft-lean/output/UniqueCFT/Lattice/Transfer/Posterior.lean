module

public import UniqueCFT.Lattice.Observation.Gibbs
public import UniqueCFT.Lattice.Mixing.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An average posterior odds bound for finite Gibbs graphs controls every
bounded separated pairing by the signed Gaussian likelihood of one test. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Observation Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype X]

/-- Mean absolute posterior prediction, with the report density canceled. -/
def prediction (p : X → ℝ) (S : X → E) (u : X → ℝ) : ℝ :=
  ∫ y, |Mixture.density (p * u) S y| ∂stdGaussian E

variable {p : X → ℝ} {S : X → E} {u v : X → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weighted_mean (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (S : X → E)
    (u : X → ℝ) (y : E) :
    Mixture.density p S y * Mixture.mean p S u y = Mixture.density (p * u) S y := by
  rw [Mixture.mean_eq_div, Pi.div_apply, mul_div_cancel₀ _ (Mixture.density_pos p S hp h1 y).ne']

theorem pairing_le_of_cov (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hv : ∀ x, |v x| ≤ 1) {Γ : E → ℝ}
    (hc : ∀ᵐ y ∂stdGaussian E, |Mixture.cov p S u v y| ≤ Γ y)
    (hi : Integrable (fun y => Mixture.density p S y * Γ y) (stdGaussian E)) :
    |∑ x, p x * u x * v x| ≤
      (∫ y, Mixture.density p S y * Γ y ∂stdGaussian E) + prediction p S u := by
  have he (x : X) : p x * u x * v x = (p * (u * v)) x := mul_assoc _ _ _
  simp_rw [he]
  rw [← Mixture.integral_density (p * (u * v)) S, prediction,
    ← integral_add hi (Mixture.integrable_density (p * u) S).abs]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae
    (Mixture.integrable_density _ _).abs (hi.add (Mixture.integrable_density _ _).abs) ?_)
  filter_upwards [hc] with y hy
  have hD := (Mixture.density_pos p S hp h1 y).le
  have hm := Mixture.abs_mean_le p S v hp h1 hv y
  have hw : Mixture.density (p * (u * v)) S y =
      Mixture.density p S y * Mixture.cov p S u v y +
        Mixture.density (p * u) S y * Mixture.mean p S v y := by
    rw [Mixture.cov, ← weighted_mean hp h1 S u, ← weighted_mean hp h1 S (u * v)]
    ring
  rw [hw]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left hy hD
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hm

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {J : V → V → ℝ} {g : V → ℝ} {A H : Finset V}
    {F G : (V → Bool) → ℝ} {r : I → V} {w : I → E}

omit [DecidableEq V] in
lemma average_abs_le_one (J : V → V → ℝ) (g : V → ℝ) (hf : ∀ σ, |F σ| ≤ 1) :
    DSS.average J g (fun σ => |F σ|) ≤ 1 := by
  rw [DSS.average, div_le_iff₀ (DSS.part_pos _ _), one_mul]
  exact Finset.sum_le_sum fun σ _ => mul_le_of_le_one_right (DSS.mass_pos J g σ).le (hf σ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem posterior_cov_le (hw : Signal.Orthogonal w) (lF : SpinLocal A F) (lG : SpinLocal H G)
    (hf : ∀ σ, |F σ| ≤ 1) (hg : ∀ σ, |G σ| ≤ 1) (y : E) {C : ℝ} (hC : 1 ≤ C)
    (hc : CrossRatioBound (blockWeight J (g + Gibbs.field r w y) A H) C) :
    |Mixture.cov (Gibbs.prior J g) (Signal.linear w (Gibbs.spin r)) F G y| ≤ C - 1 := by
  rw [Mixture.cov, Gibbs.mean_eq J g r hw, Gibbs.mean_eq J g r hw, Gibbs.mean_eq J g r hw]
  refine (covariance_of_crossRatio hc hC lF lG).trans ?_
  have h0 := sub_nonneg.mpr hC
  exact (mul_le_of_le_one_right (mul_nonneg h0 (average_abs_nonneg _ _ _))
    (average_abs_le_one _ _ hg)).trans (mul_le_of_le_one_right h0 (average_abs_le_one _ _ hf))

/-- The field and covariance bounds use precisely the same observation,
including its true density in the expectation of the odds budget. -/
theorem pairing_le_of_posterior_odds (hw : Signal.Orthogonal w) (lF : SpinLocal A F)
    (lG : SpinLocal H G) (hf : ∀ σ, |F σ| ≤ 1) (hg : ∀ σ, |G σ| ≤ 1)
    {C : E → ℝ} (hC : ∀ᵐ y ∂stdGaussian E, 1 ≤ C y ∧
      CrossRatioBound (blockWeight J (g + Gibbs.field r w y) A H) (C y))
    (hi : Integrable (fun y => Mixture.density (Gibbs.prior J g)
      (Signal.linear w (Gibbs.spin r)) y * (C y - 1)) (stdGaussian E)) :
    |∑ σ, Gibbs.prior J g σ * F σ * G σ| ≤
      (∫ y, Mixture.density (Gibbs.prior J g) (Signal.linear w (Gibbs.spin r)) y *
        (C y - 1) ∂stdGaussian E) +
      prediction (Gibbs.prior J g) (Signal.linear w (Gibbs.spin r)) F := by
  apply pairing_le_of_cov (Gibbs.prior_nonneg J g) (Gibbs.prior_sum J g) hg _ hi
  exact hC.mono fun y hy => posterior_cov_le hw lF lG hf hg y hy.1 hy.2

end UniqueCFT.Transfer
end
