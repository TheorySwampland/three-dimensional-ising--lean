module

public import NonzeroQFT.Magnetization
public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.SelectionMoment

/-! A lower bound on the variance of the selection probe from its central plateau. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory
open scoped BigOperators

private theorem selectionProbe_one_of_coordinate_bound {N : ℕ} (hN : 0 < (N : ℝ))
    {x : Site} (hx : ∀ i, -(N : ℤ) ≤ 4 * x i ∧ 4 * x i ≤ (N : ℤ)) :
    selectionProbe.test (latticePoint (N : ℝ)⁻¹ x) = 1 := by
  apply selectionProbeBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖latticePoint (N : ℝ)⁻¹ x‖ ≤ 1 / 4
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr
  intro i
  rw [latticePoint, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hN),
    ← div_eq_inv_mul, div_le_iff₀ hN, abs_le]
  obtain ⟨hl, hu⟩ := hx i
  have hl' : -(N : ℝ) ≤ 4 * (x i : ℝ) := by exact_mod_cast hl
  have hu' : 4 * (x i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu
  exact ⟨by linarith, by linarith⟩

private theorem selectionProbe_inner_box_card (N : ℕ) :
    (1 / 16 : ℝ) ^ 3 * (N : ℝ) ^ 3 ≤ ((box (N / 16)).card : ℝ) := by
  let k := N / 16
  have hI : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard : (box k).card = (2 * k + 1) ^ 3 := by
    simp [box, hI]
  change _ ≤ ((box k).card : ℝ)
  have h : N ≤ 16 * (2 * k + 1) := by dsimp [k]; omega
  have h' : (N : ℝ) ≤ 16 * (2 * (k : ℝ) + 1) := by exact_mod_cast h
  rw [hcard, ← mul_pow]
  push_cast
  gcongr
  linarith

/-- Counting base sites and displacements in the central plateau gives a lower bound
on the square of the probe normalization in terms of the inner-box susceptibility. -/
theorem CriticalState.selectionProbe_normalization_lower (ν : CriticalState) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 32 ≤ N →
      c * ((N : ℝ)⁻¹) ^ 3 * boxSusceptibility ν (N / 16) ≤
        (normalization ν selectionProbe ((N : ℝ)⁻¹)) ^ 2 := by
  refine ⟨(1 / 16) ^ 3, by norm_num, ?_⟩
  intro N hN
  let k := N / 16
  let a := (N : ℝ)⁻¹
  let B := box k
  let w := fun x => selectionProbe.test (latticePoint a x)
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 < a := inv_pos.mpr hNpos
  have hone (h : Site) (hh : h ∈ B) (x : Site) (hx : x ∈ B) : w x * w (x + h) = 1 := by
    have hcoord (y : Site) (hy : y ∈ B) (i : Fin 3) : -(k : ℤ) ≤ y i ∧ y i ≤ (k : ℤ) :=
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
    have hk : 8 * k ≤ N := by dsimp [k]; omega
    have hleft : w x = 1 := selectionProbe_one_of_coordinate_bound hNpos fun i => by
      have hi := hcoord x hx i
      omega
    have hright : w (x + h) = 1 := selectionProbe_one_of_coordinate_bound hNpos fun i => by
      have hi := hcoord x hx i
      have hj := hcoord h hh i
      change _ ≤ 4 * (x i + h i) ∧ 4 * (x i + h i) ≤ _
      omega
    rw [hleft, hright, one_mul]
  have hsum : (∑ h ∈ B, ∑ x ∈ B, w x * w (x + h) * spinCorrelation ν h) =
      (B.card : ℝ) * boxSusceptibility ν k := by
    change _ = (B.card : ℝ) * ∑ h ∈ B, spinCorrelation ν h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    calc
      _ = ∑ _x ∈ B, spinCorrelation ν h :=
        Finset.sum_congr rfl fun x hx => by rw [hone h hh x hx, one_mul]
      _ = _ := by simp
  have hraw := rawMagnetization_product_sum_le ha (isMagnetizationAtMesh ha) (spinCorrelation ν)
    ν.correlate ν.spinCorrelation_nonneg selectionProbe_compact selectionProbe_compact
    selectionProbe.nonnegative selectionProbe.nonnegative B B
  change a ^ 6 * (∑ h ∈ B, ∑ x ∈ B, w x * w (x + h) * spinCorrelation ν h) ≤ _ at hraw
  rw [hsum] at hraw
  have hχ : 0 ≤ boxSusceptibility ν k := Finset.sum_nonneg fun h _ => ν.spinCorrelation_nonneg h
  rw [normalization, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  change (1 / 16 : ℝ) ^ 3 * a ^ 3 * boxSusceptibility ν k ≤ _
  calc
    _ = a ^ 6 * (((1 / 16 : ℝ) ^ 3 * (N : ℝ) ^ 3) * boxSusceptibility ν k) := by
      dsimp [a]
      field_simp [hNpos.ne']
    _ ≤ a ^ 6 * ((B.card : ℝ) * boxSusceptibility ν k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (selectionProbe_inner_box_card N) hχ)
        (pow_nonneg ha.le _)
    _ ≤ _ := by simpa only [pow_two] using hraw

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
