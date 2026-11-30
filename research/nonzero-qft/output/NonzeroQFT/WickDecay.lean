module

public import NonzeroQFT.OSGrowth
public import NonzeroQFT.Tile

/-! A summable tile envelope for the Wick bound on the weighted source. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The insertion weight of order four is bounded by a single summable function of
the tile index, uniformly at positive reciprocal integer meshes. -/
theorem exists_tile_insertionDecay_bound :
    ∃ D : Site → ℝ, Summable D ∧ (∀ k, 0 ≤ D k) ∧ ∀ (N : ℕ), 0 < N → ∀ x : Site,
      |insertionDecay 4 (latticePoint (N : ℝ)⁻¹ x)| ≤ D (tileIndex N x) := by
  let D (k : Site) : ℝ := 10 ^ 4 / (1 + ‖latticePoint 1 k‖) ^ 4
  have hD : Summable D := by
    simpa only [D, div_eq_mul_inv, inv_pow] using
      summable_one_add_latticePoint_norm_pow_inv.mul_left ((10 : ℝ) ^ 4)
  refine ⟨D, hD, fun k => by dsimp [D]; positivity, ?_⟩
  intro N hN x
  let y := latticePoint (N : ℝ)⁻¹ x
  let r := Real.sqrt (1 + ∑ i, y i ^ 2)
  have hr : 1 ≤ r := calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hnorm : ‖y‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hrpos.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    exact (Finset.single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hindex : 1 + ‖latticePoint 1 (tileIndex N x)‖ ≤ 10 * r := by
    have ht : ‖latticePoint 1 (tileIndex N x)‖ ≤ 8 * ‖y‖ + 1 := tileIndex_norm_le N hN x
    linarith
  change |(r ^ 4)⁻¹| ≤ D (tileIndex N x)
  rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hrpos.le 4))]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (r ^ 4)⁻¹ * (10 * r) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hindex 4) (by positivity)
    _ = (10 : ℝ) ^ 4 := by
      rw [mul_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 4 hrpos.ne'), mul_one]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
