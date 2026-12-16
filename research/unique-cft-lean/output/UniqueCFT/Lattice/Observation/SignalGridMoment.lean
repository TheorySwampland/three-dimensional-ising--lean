module

public import UniqueCFT.Lattice.Observation.SignalGridBound
public import UniqueCFT.Observation.MixtureInverse
public import UniqueCFT.Observation.Entropy.LogPower

/-! Whole-domain likelihood moments for a bounded critical Ising readout.
The same lattice second-moment theorem works at the amplified signal, so
no decomposition into successive small observations is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Signal Overlap Mixture

universe u w

/-- Every fixed real order at least one, with both signs. -/
theorem exists_grid_moments (ν : CriticalState) {L d a : ℝ}
    (hL : 0 < L) (hd : 0 < d) (ha : 1 ≤ a) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {I : Type u} [Fintype I] (x : I → ↥T), Function.Injective x →
        (∀ i j, (latticeRadius ((x j).val - (x i).val) : ℝ) ≤ L * R) →
        ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : I → E),
          Orthogonal v → (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν R) →
          let P := density (gridPrior T) (fun ω => t • linear v (spin x) ω)
          RpowBound (stdGaussian E) P a K ∧ RpowBound (stdGaussian E) P (-a) K := by
  obtain ⟨K, hK, h⟩ := exists_grid_second_moment.{u,w} ν hL hd (amplification a * t)
  refine ⟨K, hK, ?_⟩
  intro R hR T I _ x hx hdiam E _ _ _ _ _ v hv hw
  apply rpowBound_of_amplified _ _ (gridPrior_nonneg T) (gridPrior_sum T) ha
  simpa only [mul_smul] using h R hR x hx hdiam v hv hw

/-- In particular every fixed absolute log moment admits a bound
uniform over all masks, meshes and ambient finite volumes. -/
theorem exists_grid_log_moment (ν : CriticalState) {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {I : Type u} [Fintype I] (x : I → ↥T), Function.Injective x →
        (∀ i j, (latticeRadius ((x j).val - (x i).val) : ℝ) ≤ L * R) →
        ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : I → E),
          Orthogonal v → (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν R) →
          AbsMomentBound (stdGaussian E)
            (fun y => Real.log (density (gridPrior T) (linear v (spin x)) y)) m K := by
  obtain ⟨K, hK, h⟩ := exists_grid_second_moment.{u,w} ν hL hd (amplification 1)
  refine ⟨m.factorial * (1 + K),
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (add_pos zero_lt_one hK), ?_⟩
  intro R hR T I _ x hx hdiam E _ _ _ _ _ v hv hw
  exact AbsMomentBound.log_of_inverse
    (isDensity _ _ (gridPrior_nonneg T) (gridPrior_sum T))
    (rpowBound_inv_of_amplified _ _ (gridPrior_nonneg T) (gridPrior_sum T)
      (h R hR x hx hdiam v hv hw)) m

end UniqueCFT.Observation.Gibbs
end
