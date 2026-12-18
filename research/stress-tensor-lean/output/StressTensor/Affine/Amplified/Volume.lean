module

public import UniqueCFT.Lattice.Observation.SignalMarginal

/-! Keep the number of observed sites explicit in the amplified grid
bound. The dyadic envelope for unit volume is independent of M. A window
containing at most M³ s³ sites multiplies the cost of each level by M³,
so the logarithm of the final second moment grows at most as M⁶. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Filter UniqueCFT UniqueCFT.Observation
open UniqueCFT.Observation.Gibbs UniqueCFT.Observation.Signal UniqueCFT.Overlap
open scoped Topology

private theorem exponent_le (A B t : ℝ) (hB : 0 ≤ B) {M : ℝ} (hM : 1 ≤ M) :
    (A * M ^ 3) ^ 2 * (t ^ 2) ^ 2 / 2 + t ^ 2 * (M ^ 3 * B) ≤
      (A ^ 2 * (t ^ 2) ^ 2 / 2 + t ^ 2 * B + 1) * M ^ 6 := by
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide : 3 ≤ 6))
    (mul_nonneg (sq_nonneg t) hB)
  linarith only [hp, show (0 : ℝ) ≤ M ^ 6 by positivity]

theorem grid_bound (ν : CriticalState) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s M : ℝ), 1 ≤ s → 1 ≤ M →
      ∀ {T : Finset Site} {I : Type} [Fintype I] (a : I → ↥T), Function.Injective a →
        (Fintype.card I : ℝ) ≤ M ^ 3 * s ^ 3 →
        ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : I → E),
          Orthogonal v → (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν s) →
          RpowBound (stdGaussian E) (Mixture.density (gridPrior T)
            (fun ω => t • linear v (spin a) ω)) 2 (Real.exp (K * M ^ 6)) := by
  obtain ⟨C, hC, he⟩ := exists_gridEnvelope.{0} ν
  obtain ⟨γ, B, hγ, hB, hc⟩ := exists_grid_cost ν hC (show (0 : ℝ) < 1 from one_pos) hd
  let A := ((Fintype.card GridColor.Color : ℝ) * (2 * 1 * B)) /
    (1 - (1 / 2 : ℝ) ^ (3 / 2 - 2 * γ))
  refine ⟨A ^ 2 * (t ^ 2) ^ 2 / 2 + t ^ 2 * B + 1, by positivity, ?_⟩
  intro s M hs hM T I _ a ha hV E _ _ _ _ _ v hv hw
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hs (show (1 : ℝ) < 2 by norm_num)
  have hcost (k : ℕ) (hk : k ≤ n) :
      M ^ 3 * s ^ 3 * (d / varianceScale ν s) * gridEnvelope ν C k ^ 2 ≤
        (M ^ 3 * B) * dyadicWidth (n + 1) k ^ (-(2 * γ)) := by
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_left
      (hc s n hn hn' k hk) (show 0 ≤ M ^ 3 by positivity)
  have hstep (k : ℕ) (hk : k < n + 1) :=
    gridPredictorStep a ha k (grid_block_size (one_le_pow₀ hM (n := 3)) hn
      (Nat.le_of_lt_succ hk)) (he a k)
  have ht : M ^ 3 * s ^ 3 * (d / varianceScale ν s) * gridEnvelope ν C n ^ 2 ≤ M ^ 3 * B := by
    simpa only [dyadicWidth, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Real.one_rpow,
      mul_one] using hcost n le_rfl
  apply (hv.rpowBound_of_dyadic (C := GridColor.Color)
    (J := fun k => ↥(GridColor.blocks (fun i => (a i).val) (2 ^ k)))
    (R := fun _ => ↥T → Bool)
    (gridPredictor a) (n + 1) (gridEnvelope ν C) (gridPrior_nonneg T) (gridPrior_sum T)
    (gridPredictor_zero a) hstep hw hV zero_le_one
    (div_nonneg hd.le (varianceScale_pos ν (zero_lt_one.trans_le hs)).le)
    (by positivity : 0 ≤ M ^ 3 * B) hγ
    (fun k hk => hcost k (Nat.le_of_lt_succ hk)) (fun i ω => (he a n i ω).2) ht t).mono
  apply Real.exp_le_exp.mpr
  refine le_trans (le_of_eq ?_) (exponent_le A B t hB.le hM)
  unfold A
  ring

/-- Transfer the polynomial volume dependence to the actual marginal of
the infinite critical state, without any estimate on its smallest atom. -/
theorem marginal_bound (ν : CriticalState) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s M : ℝ), 1 ≤ s → 1 ≤ M →
      ∀ {T : Finset Site} {I : Type} [Fintype I] (a : I → ↥T), Function.Injective a →
        (Fintype.card I : ℝ) ≤ M ^ 3 * s ^ 3 →
        ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (v : I → E),
          Orthogonal v → (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν s) →
          RpowBound (stdGaussian E)
            (Mixture.density (fun ρ : ↥T → Bool =>
              ν.val.toMeasure.real {σ | ∀ i : ↥T, σ i.val = ρ i})
              (fun ω => t • linear v (spin a) ω)) 2 (Real.exp (K * M ^ 6)) := by
  obtain ⟨K, hK, h⟩ := grid_bound ν hd t
  refine ⟨K, hK, ?_⟩
  intro s M hs hM T I _ a ha hV E _ _ _ _ _ v hv hw
  refine Mixture.rpowBound_two_of_tendsto (q := boxMarginal T) _ _ (tendsto_boxMarginal ν T) ?_
  filter_upwards [eventually_subset_box T] with N hN
  rw [density_boxMarginal hN a]
  exact h s M hs hM _ (boxSite_injective hN ha) hV v hv hw

end StressTensor.Affine.Amplified
end
