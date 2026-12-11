module

public import NonGaussianQFT.Annulus.Basic

/-! Scalar estimates for the layers and the final correction at a susceptibility
record. The square of the record weight cancels the change in volume, leaving
only the small factor from the choice of record exponent. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

private theorem record_volume_eq (d t : ℕ) {N j : ℕ} (hj : j ≤ N) (L : ℝ) :
    (rad d t N 0 : ℝ)^3 * (L^2)^j =
      (rad d t N j : ℝ)^3 * (((d : ℝ)^24 * L)^j)^2 := by
  have he := rad_mul d t (Nat.zero_le j) hj
  rw [Nat.sub_zero] at he
  rw [← he, Nat.cast_mul, Nat.cast_pow, pow_mul']
  ring

/-- At a record, the cost of each weighted layer is controlled by the
initial scale up to the square of the slack in the record factor. -/
theorem record_layer_le (ν : CriticalState) {C L : ℝ} {d t N j : ℕ}
    (hL : 1 ≤ L) (hj : j ≤ N)
    (hr : ∀ i ≤ N, boxSusceptibility ν (rad d t N 0) ≤
      C * ((d : ℝ)^24 * L)^i * boxSusceptibility ν (rad d t N i)) :
    ((d : ℝ)^24 * L)^j * ((rad d t N j : ℝ)^3 / boxSusceptibility ν (rad d t N j)) ≤
      C * ((rad d t N 0 : ℝ)^3 / boxSusceptibility ν (rad d t N 0)) * (L^2)^j := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_div_iff₀ (ν.boxSusceptibility_pos _) (ν.boxSusceptibility_pos _),
    mul_assoc C, record_volume_eq d t hj]
  have hL' : 0 < L := zero_lt_one.trans_le hL
  refine (mul_le_mul_of_nonneg_left (hr j hj) (by positivity)).trans_eq ?_
  ring

/-- The last radius belongs to a fixed finite set. Bounding its susceptibility
there gives a uniform estimate for the cost of the final correction. -/
theorem exists_record_last_bound (ν : CriticalState) {C : ℝ} (hC : 1 ≤ C) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t N : ℕ) (L : ℝ), 0 < t → t < d^16 → 1 ≤ L →
      (∀ i ≤ N, boxSusceptibility ν (rad d t N 0) ≤
        C * ((d : ℝ)^24 * L)^i * boxSusceptibility ν (rad d t N i)) →
      boxSusceptibility ν (rad d t N 0) ≤
        K * ((rad d t N 0 : ℝ)^3 / boxSusceptibility ν (rad d t N 0)) * (L^2)^N := by
  let B := 1 + ∑ i ∈ Finset.range (d^16), boxSusceptibility ν i ^ 2
  have hB : 0 < B := by unfold B; positivity
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C^2 * B, by positivity, ?_⟩
  intro t N L ht htd _ hr
  have hm : boxSusceptibility ν t ^ 2 ≤ B * (t : ℝ)^3 := by
    have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
    refine le_trans ?_ (le_mul_of_one_le_right hB.le (one_le_pow₀ ht'))
    exact (Finset.single_le_sum (f := fun i => boxSusceptibility ν i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.mpr htd)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hx := ν.boxSusceptibility_pos (rad d t N 0)
  have hN := hr N le_rfl
  rw [rad_last] at hN
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hx, ← sq,
    mul_assoc (C^2 * B), record_volume_eq d t (le_refl N), rad_last]
  refine (pow_le_pow_left₀ hx.le hN 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq ?_
  ring

/-- The first layers have bounded cost. For all later layers the prefix tail
absorbs the slack in the record factor, giving a geometric series. -/
theorem record_geometric_sum_le {ρ ξ L : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hξ : ξ < 1) (hL : 1 ≤ L) (hL' : L ≤ 2)
    (hρξ : L^2 * ρ ≤ ξ) (hn : (L^2)^n ≤ 2) (N : ℕ) :
    (∑ j ∈ Finset.range N, (L^2)^(j+1) * (if j < n then 1 else ρ^j)) ≤
      2 * (n : ℝ) + 4 / (1 - ξ) := by
  have hξ₀ : 0 ≤ ξ := le_trans (by positivity) hρξ
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hL₂ : L^2 ≤ 4 := (pow_le_pow_left₀ hL₀ hL' 2).trans_eq (by norm_num)
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((if j < n then (2 : ℝ) else 0) + 4 * ξ^j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < n
      · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
        exact (pow_le_pow_right₀ (one_le_pow₀ hL) hj).trans
          (hn.trans (le_add_of_nonneg_right (by positivity)))
      · rw [ite_eq_right hj, ite_eq_right hj, zero_add, pow_succ', mul_assoc, ← mul_pow]
        exact mul_le_mul hL₂ (pow_le_pow_left₀ (by positivity) hρξ j)
          (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
      apply add_le_add
      · have hsub : (Finset.range N).filter (fun j => j < n) ⊆ Finset.range n :=
          fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
        simpa [mul_comm] using Finset.sum_le_sum_of_subset_of_nonneg (f := fun _ => (2 : ℝ))
          hsub (fun _ _ _ => by norm_num)
      · rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hs := hasSum_geometric_of_lt_one hξ₀ hξ
        exact (hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hξ₀ _)).trans_eq hs.tsum_eq

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
