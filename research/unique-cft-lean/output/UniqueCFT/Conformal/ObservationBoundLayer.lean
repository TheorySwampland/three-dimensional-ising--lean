module

public import UniqueCFT.Conformal.ObservationBoundAligned
public import UniqueCFT.Observation.MaskParameterGrid

/-! The concrete dyadic observation strength. It is constant on each
half-open layer, including every cell touching an interface. The common
outer support is contained in the closed cube of radius 2^K. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

namespace Tiling

theorem measurableSet_cube (r : ℝ) : MeasurableSet (cube r) := by
  have he : cube r = Set.univ.pi (fun _ => Set.Ico (-r) r) := by
    ext x
    simp [cube, Set.mem_pi]
  rw [he]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurableSet_region (k : ℕ) : MeasurableSet (region k) := by
  cases k with
  | zero => exact measurableSet_cube 1
  | succ k => exact (measurableSet_cube _).diff (measurableSet_cube _)

theorem cube_subset_closedBall (r : ℝ) (hr : 0 ≤ r) :
    cube r ⊆ Metric.closedBall (0 : Point 2) r := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => abs_le.mpr ⟨(hx i).1, (hx i).2.le⟩

/-- The layer whose side length is r receives strength r^(Δ−3/2).
Outside the whole observation box the strength is zero. -/
def layerDose (N K : ℕ) (Δ : ℝ) (x : Point 2) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (region k).indicator (fun _ => width N k ^ (Δ - 3/2)) x

variable {N K k : ℕ} {x : Point 2}

theorem layerDose_eq (N : ℕ) (Δ : ℝ) (hk : k ≤ K) (hx : x ∈ region k) :
    layerDose N K Δ x = width N k ^ (Δ - 3/2) := by
  unfold layerDose
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [Set.indicator_of_mem hx]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hy => hj (region_index_unique hy hx)) _

theorem layerDose_tile (Δ : ℝ) (hN : 0 < N) (p : ↥(grid N K))
    (hx : x ∈ tile (width N p.val.1) p.val.2) :
    layerDose N K Δ x = width N p.val.1 ^ (Δ - 3/2) :=
  layerDose_eq N Δ (mem_grid.mp p.property).1
    (tile_subset_region hN (mem_grid.mp p.property).2 hx)

theorem layerDose_zero (N : ℕ) (Δ : ℝ) (hx : x ∉ cube (2 ^ K)) : layerDose N K Δ x = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have hpow : (2 : ℝ)^k ≤ 2^K :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  exact Set.indicator_of_notMem (fun hy => hx (cube_mono hpow (region_subset k hy))) _

theorem compact_layerDose (N K : ℕ) (Δ : ℝ) :
    Spin.CompactDose (Metric.closedBall 0 ((2 : ℝ)^K)) (layerDose N K Δ) := by
  refine ⟨isCompact_closedBall _ _, ?_, ?_, ?_⟩
  · exact Finset.measurable_fun_sum _ fun k _ =>
      measurable_const.indicator (measurableSet_region k)
  · refine ⟨∑ k ∈ Finset.range (K + 1), |width N k ^ (Δ - 3/2)|, fun x => ?_⟩
    unfold layerDose
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases hx : x ∈ region k
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
  · exact fun x hx => layerDose_zero N Δ fun h =>
      hx (cube_subset_closedBall _ (by positivity) h)

/-- The core is the unit cube and the support of the test can lie in
any strictly smaller Euclidean ball. -/
theorem layerDose_core (N K : ℕ) (Δ : ℝ) (hx : x ∈ cube 1) :
    layerDose N K Δ x = (N : ℝ) ^ (3/2 - Δ) := by
  rw [layerDose_eq N Δ (Nat.zero_le K) (show x ∈ region 0 from hx)]
  simp only [width, Nat.zero_sub, pow_zero, one_div, Real.inv_rpow (Nat.cast_nonneg N)]
  rw [← Real.rpow_neg (Nat.cast_nonneg N), neg_sub]

theorem coord_sq_le (x : Point 2) (i : Fin 3) : x i ^ 2 ≤ sqLength x := by
  simpa only [sqLength, dotProduct, sq] using
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem layerDose_test (N K : ℕ) (Δ : ℝ) {f : RealTest}
    (hf : ∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) :
    ∀ x, f x ≠ 0 → layerDose N K Δ x = (N : ℝ) ^ (3/2 - Δ) := by
  intro x hx
  apply layerDose_core
  intro i
  have hl := (coord_sq_le x i).trans_lt (hf x (subset_tsupport (f : Point 2 → ℝ) hx))
  constructor <;> nlinarith

end Tiling
end UniqueCFT.Observation
end
