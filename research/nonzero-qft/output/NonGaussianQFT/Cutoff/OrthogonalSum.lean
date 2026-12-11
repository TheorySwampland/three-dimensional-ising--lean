module

public import NonGaussianQFT.Energy.Form

/-! Geometric decay of the interactions between different scales allows the
sum of their inverse energies to be estimated without a factor of the number
of scales. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private def kernel (i j : ℕ) : ℝ := (1/2 : ℝ) ^ (i - j + (j - i))

private theorem kernel_comm (i j : ℕ) : kernel i j = kernel j i := by
  rw [kernel, kernel, add_comm]

/-- The missing tail to the left of zero improves the row bound by `2⁻ⁱ`. -/
private theorem kernel_row (i N : ℕ) :
    ∑ j ∈ Finset.range N, kernel i j ≤ 3 - (1/2 : ℝ)^i := by
  induction i generalizing N with
  | zero =>
      have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
      have h := hs.summable.sum_le_tsum (Finset.range N) (by intros; positivity)
      rw [hs.tsum_eq] at h
      norm_num [kernel] at h ⊢
      exact h
  | succ i ih =>
      cases N with
      | zero =>
          rw [Finset.range_zero, Finset.sum_empty]
          linarith only [pow_le_one₀ (n := i+1) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
      | succ N =>
          have hstep (j : ℕ) : kernel (i+1) (j+1) = kernel i j := by simp [kernel]
          have hzero : kernel (i+1) 0 = (1/2 : ℝ)^(i+1) := by simp [kernel]
          rw [Finset.sum_range_succ']
          simp only [hstep, hzero, pow_succ]
          linarith only [ih N]

private theorem kernel_sum (N : ℕ) (P : ℕ → ℝ) (hP : ∀ i, 0 ≤ P i) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, kernel i j * (P i + P j)) ≤
      6 * ∑ i ∈ Finset.range N, P i := by
  have hrow : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, kernel i j * P i) ≤
      3 * ∑ i ∈ Finset.range N, P i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((kernel_row i N).trans (sub_le_self _ (by positivity))) (hP i)
  have hcol : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, kernel i j * P j) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, kernel i j * P i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [kernel_comm]
  simp only [mul_add, Finset.sum_add_distrib, hcol]
  linarith only [hrow]

/-- A geometric bound on the inverse covariance between two scales
implies a bound on the energy of their whole sum. -/
theorem energy_sum_le_of_cross {ν : CriticalState} (h : HasEnergyBound ν) (N : ℕ)
    (u : ℕ → Profile) (P : ℕ → ℝ) (hP : ∀ i, 0 ≤ P i) {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ i j : ℕ, i ≤ j → j < N →
      |cross ν (u j) (u i)| ≤ K * (1/2 : ℝ)^(j-i) * (P i + P j)) :
    energy ν (∑ i ∈ Finset.range N, u i) ≤ 6 * K * ∑ i ∈ Finset.range N, P i := by
  have hentry (i j : ℕ) (hi : i < N) (hj : j < N) :
      cross ν (u i) (u j) ≤ K * (kernel i j * (P i + P j)) := by
    refine (le_abs_self _).trans ?_
    rcases le_total i j with hij | hji
    · rw [h.cross_symm]
      simpa only [kernel, Nat.sub_eq_zero_of_le hij, zero_add, mul_assoc] using hpair i j hij hj
    · rw [add_comm (P i)]
      simpa only [kernel, Nat.sub_eq_zero_of_le hji, add_zero, mul_assoc] using hpair j i hji hi
  rw [← h.form_self]
  simp only [map_sum, LinearMap.sum_apply, h.form_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, K * (kernel i j * (P i + P j)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hentry i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ ≤ 6 * K * ∑ i ∈ Finset.range N, P i := by
      simp only [← Finset.mul_sum]
      rw [mul_comm 6, mul_assoc]
      exact mul_le_mul_of_nonneg_left (kernel_sum N P hP) hK

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
