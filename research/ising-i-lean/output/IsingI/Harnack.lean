module

public import IsingI.Harnack.Basic
public import IsingI.Harnack.Separator
public import IsingI.Harnack.Propagation
import IsingI.Interior

/-!
# Harnack comparison with arbitrary exterior holes

Only the ordinary finite free graph is used. From a weighted maximum of
a long leg, a positive separator charge propagates the value to a large
distant window. An unweighted second-moment estimate there reaches every
point of the original cube. None of the steps compares two different
deletions, or requires the exterior graph to be symmetric or connected.
-/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

variable {L r : ℕ} {C : ℝ} {o p : Site} {T : Finset Site}

private theorem average_cancel {c C R S X Y : ℝ} (hc : 0 < c) (hC : 0 < C) (hR : 0 < R)
    (hhigh : R^3 * Y ≤ C * S) (hlow : c^2 * S ≤ 54 * X * R^3) :
    Y ≤ (54 * C / c^2) * X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (pow_pos hR 3)).mp
  linarith only [mul_le_mul_of_nonneg_left hhigh (sq_nonneg c),
    mul_le_mul_of_nonneg_left hlow hC.le]

/-- An intact cube comparison at all separations suffices for a uniform
Harnack constant, with the very same buffer enlargement. -/
theorem comparison_of_interior (ν : CriticalState) {c : ℝ} (hL : 6 ≤ L)
    (hc : 0 < c) (hcomp : InteriorLower ν L c) :
    ∃ C : ℝ, 1 ≤ C ∧ Comparison L C := by
  obtain ⟨K, hK, hscale⟩ := density_scale ν
  let A := 9 * 128 * 27^3 * K / c^3
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max 1 (54 * A / c^2), le_max_left _ _, ?_⟩
  intro r hr o T hT y hyo v hv x hx
  by_cases hy : y ∈ T
  · have hhigh : (r : ℝ)^3 * G T y v ≤ A * (∑ u ∈ window o r, G T y u) := by
      calc
        _ ≤ ((window o r).card : ℝ) * G T y v :=
          mul_le_mul_of_nonneg_right (window_volume o r) (G_nonneg _ _ _)
        _ = ∑ _u ∈ window o r, G T y v := by simp
        _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun _ hu =>
            propagate hL hc hcomp hscale hr hT hy hyo hv hu
    exact (average_cancel hc hA (Nat.cast_pos.mpr hr) hhigh
      (from_window hL hc hcomp hr hT hy hx)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (G_nonneg _ _ _))
  · simp [G, hy]

/-- For any finite lattice domain containing the buffer around o,
every distant source gives comparable correlations throughout the inner
cube. The long leg may vanish identically. -/
theorem exists_comparison (ν : CriticalState) :
    ∃ (L : ℕ) (C : ℝ), 6 ≤ L ∧ 1 ≤ C ∧ Comparison L C := by
  obtain ⟨L, c, hL, hc, hcomp⟩ := interior_lower ν
  obtain ⟨C, hC, hh⟩ := comparison_of_interior ν (by omega) hc hcomp
  exact ⟨L, C, by omega, hC, hh⟩

theorem center_mem (o : Site) (r : ℕ) : o ∈ translate o (box r) :=
  mem_cube.mpr (by rw [sub_self, latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _)

/-- The max-min form of the one-cube comparison. -/
theorem Comparison.max_min (h : Comparison L C) (hr : 0 < r)
    (hT : translate o (box (L*r)) ⊆ T) (y : Site) (hy : L*r ≤ latticeRadius (y-o)) :
    (translate o (box r)).sup' ⟨o, center_mem o r⟩ (G T y) ≤
      C * (translate o (box r)).inf' ⟨o, center_mem o r⟩ (G T y) := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' (s := translate o (box r))
    ⟨o, center_mem o r⟩ (G T y)
  rw [hmin]
  exact Finset.sup'_le _ _ (fun z hz => h r hr o T hT y hy z hz x hx)

private theorem G_comm (T : Finset Site) (x y : Site) : G T x y = G T y x := by
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · exact (grid_correlation T ⟨x,hx⟩ ⟨y,hy⟩).symm.trans <|
        (correlation_symm _ _ _ _).trans (grid_correlation T ⟨y,hy⟩ ⟨x,hx⟩)
    · simp [G, hy]
  · simp [G, hx]

/-- Across two buffered cubes compare all pairs of inner points with
the pair of centers, with no reflection hypothesis on the exterior. -/
theorem Comparison.two_cube (h : Comparison L C) (hC : 0 ≤ C) (hr : 0 < r)
    (ho : translate o (box (L*r)) ⊆ T) (hp : translate p (box (L*r)) ⊆ T)
    (hd : L*r + r ≤ latticeRadius (p-o))
    {z w : Site} (hz : z ∈ translate o (box r)) (hw : w ∈ translate p (box r)) :
    G T z w ≤ C^2 * G T o p := by
  have hwo : L*r ≤ latticeRadius (w-o) := by
    have hw' := mem_cube.mp hw
    have ht := radius_triangle p w o
    rw [radius_symm p w] at ht
    omega
  have hop : L*r ≤ latticeRadius (o-p) := by rw [radius_symm]; omega
  rw [G_comm T z w, sq, mul_assoc]
  refine (h r hr o T ho w hwo z hz o (center_mem o r)).trans ?_
  rw [G_comm T w o]
  exact mul_le_mul_of_nonneg_left (h r hr p T hp o hop w hw p (center_mem p r)) hC

end IsingI.Harnack
end
