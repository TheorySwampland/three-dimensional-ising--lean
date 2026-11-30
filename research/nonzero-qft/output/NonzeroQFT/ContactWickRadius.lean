module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lattice bounds for a physical neighborhood of the collision set. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

private theorem mem_box_natFloor_of_latticePoint_norm_le {N : ℕ} (hN : 0 < N)
    {r : ℝ} {x : Site} (hx : ‖latticePoint (N : ℝ)⁻¹ x‖ ≤ r) :
    x ∈ box ⌊r * (N : ℝ)⌋₊ := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (norm_le_pi_norm (latticePoint (N : ℝ)⁻¹ x) i).trans hx
  rw [latticePoint, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hN'),
    ← div_eq_inv_mul] at hi
  have habs := (div_le_iff₀ hN').mp hi
  have hfloor : (x i).natAbs ≤ ⌊r * (N : ℝ)⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_natAbs, Int.cast_abs] using habs
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  rw [← Int.natCast_natAbs]
  exact_mod_cast hfloor

/-- A pair close in physical coordinates differs by a site in the corresponding lattice box. -/
theorem sub_mem_box_of_latticePoint_dist_le {N : ℕ} (hN : 0 < N) {δ : ℝ} {x y : Site}
    (h : dist (latticePoint (N : ℝ)⁻¹ x) (latticePoint (N : ℝ)⁻¹ y) ≤ δ) :
    y - x ∈ box ⌊δ * (N : ℝ)⌋₊ := by
  apply mem_box_natFloor_of_latticePoint_norm_le hN
  rw [dist_comm, dist_eq_norm] at h
  have heq : latticePoint (N : ℝ)⁻¹ (y - x) =
      latticePoint (N : ℝ)⁻¹ y - latticePoint (N : ℝ)⁻¹ x := by
    funext i
    simp [latticePoint, mul_sub]
  rwa [heq]

/-- A reciprocal mesh converts an integer physical radius to a lattice radius by multiplication. -/
theorem mem_box_mul_of_latticePoint_norm_le {N R : ℕ} (hN : 0 < N) {x : Site}
    (h : ‖latticePoint (N : ℝ)⁻¹ x‖ ≤ (R : ℝ)) : x ∈ box (R * N) := by
  simpa only [← Nat.cast_mul, Nat.floor_natCast] using
    mem_box_natFloor_of_latticePoint_norm_le hN h

/-- Choose a fixed positive physical radius whose lattice bound is eventually below the tolerance. -/
theorem eventually_contactRadius_bound {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ᶠ j in atTop, ⌊δ * (N j : ℝ)⌋₊ ≤ N j ∧
        K * (((⌊δ * (N j : ℝ)⌋₊ : ℝ) + 1) / (N j : ℝ)) < ε := by
  let δ : ℝ := min (1 / 2) (ε / (2 * (K + 1)))
  have hdenom : 0 < 2 * (K + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ * (2 * (K + 1)) ≤ ε :=
    (le_div_iff₀ hdenom).mp (min_le_right _ _)
  have hKδ : K * (2 * δ) < ε := by nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  refine ⟨δ, hδ, hδhalf, ?_⟩
  filter_upwards [hN.eventually_ge_atTop M] with j hj
  have hNj : 1 / δ < (N j : ℝ) := hM.trans_le (by exact_mod_cast hj)
  have hNjpos : 0 < (N j : ℝ) := (by positivity : 0 < 1 / δ).trans hNj
  have hlarge : 1 < δ * (N j : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hNj
  have hfloor : (⌊δ * (N j : ℝ)⌋₊ : ℝ) ≤ δ * (N j : ℝ) :=
    Nat.floor_le (mul_nonneg hδ.le hNjpos.le)
  refine ⟨Nat.floor_le_of_le ?_, ?_⟩
  · exact mul_le_of_le_one_left hNjpos.le (by linarith)
  · apply (mul_le_mul_of_nonneg_left _ hK).trans_lt hKδ
    apply (div_le_iff₀ hNjpos).mpr
    calc
      _ ≤ δ * (N j : ℝ) + 1 := add_le_add hfloor le_rfl
      _ ≤ δ * (N j : ℝ) + δ * (N j : ℝ) := add_le_add le_rfl hlarge.le
      _ = (2 * δ) * (N j : ℝ) := by ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
