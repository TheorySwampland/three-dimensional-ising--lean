module

public import UniqueCFT.Lattice.Observation.SignalGridScale
import Mathlib.Tactic.Positivity

/-! Uniform second moments of Gaussian observations on a fixed domain for
the three-dimensional critical finite free Ising law. This permits sparse
site selections, arbitrary directions and amplitudes of either sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Signal Overlap

universe u w

/-- The ambient domain can be arbitrarily large. Only the number of
observed sites and the dose per site enter the bound. -/
theorem exists_grid_second_moment_volume (ν : CriticalState) {D d : ℝ}
    (hD : 1 ≤ D) (hd : 0 < d) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {I : Type u} [Fintype I] (a : I → ↥T), Function.Injective a →
        (Fintype.card I : ℝ) ≤ D * R ^ 3 →
        ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : I → E),
          Orthogonal v → (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν R) →
          RpowBound (stdGaussian E)
            (Mixture.density (gridPrior T) (fun ω => t • linear v (spin a) ω)) 2 K := by
  obtain ⟨C, hC, he⟩ := exists_gridEnvelope.{u} ν
  obtain ⟨γ, M, hγ, hM, hc⟩ := exists_grid_cost ν hC (zero_lt_one.trans_le hD) hd
  let K := Real.exp ((((Fintype.card GridColor.Color : ℝ) * (2 * 1 * M)) /
    (1 - (1 / 2 : ℝ) ^ (3 / 2 - 2 * γ))) ^ 2 * (t ^ 2) ^ 2 / 2 + t ^ 2 * M)
  refine ⟨K, Real.exp_pos _, ?_⟩
  intro R hR T I _ a ha hV E _ _ _ _ _ v hv hw
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hR (show (1 : ℝ) < 2 by norm_num)
  have hstep (k : ℕ) (hk : k < n + 1) :=
    gridPredictorStep a ha k (grid_block_size hD hn (Nat.le_of_lt_succ hk)) (he a k)
  have ht : D * R ^ 3 * (d / varianceScale ν R) * gridEnvelope ν C n ^ 2 ≤ M := by
    simpa only [dyadicWidth, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Real.one_rpow,
      mul_one] using hc R n hn hn' n le_rfl
  exact hv.rpowBound_of_dyadic (C := GridColor.Color)
    (J := fun k => ↥(GridColor.blocks (fun i => (a i).val) (2 ^ k)))
    (R := fun _ => ↥T → Bool)
    (gridPredictor a) (n + 1) (gridEnvelope ν C) (gridPrior_nonneg T) (gridPrior_sum T)
    (gridPredictor_zero a) hstep hw hV zero_le_one
    (div_nonneg hd.le (varianceScale_pos ν (zero_lt_one.trans_le hR)).le) hM.le hγ
    (fun k hk => hc R n hn hn' k (Nat.le_of_lt_succ hk)) (fun i ω => (he a n i ω).2) ht t

/-- Diameter formulation for a bounded physical window at fixed scale R.
The constant is independent of the lattice spacing, signal dimension,
selected subset, masks and the surrounding finite free domain. -/
theorem exists_grid_second_moment (ν : CriticalState) {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {T : Finset Site} {I : Type u} [Fintype I] (a : I → ↥T), Function.Injective a →
        (∀ i j, (latticeRadius ((a j).val - (a i).val) : ℝ) ≤ L * R) →
        ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : I → E),
          Orthogonal v → (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν R) →
          RpowBound (stdGaussian E)
            (Mixture.density (gridPrior T) (fun ω => t • linear v (spin a) ω)) 2 K := by
  obtain ⟨D, _, hcount⟩ := window_bounds.{u} ν L hL
  obtain ⟨K, hK, h⟩ := exists_grid_second_moment_volume.{u,w} ν (le_max_left 1 D) hd t
  refine ⟨K, hK, ?_⟩
  intro R hR T I _ a ha hdiam
  have hc := (hcount R hR (fun i => (a i).val) (Subtype.val_injective.comp ha) hdiam).1
  have hR₀ := zero_lt_one.trans_le hR
  intro E _ _ _ _ _ v hv hw
  exact h R hR a ha (hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) v hv hw

end UniqueCFT.Observation.Gibbs
end
