module

public import UniqueCFT.Lattice.Transfer.Band
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Clearance of two-sided bulk tests from the unobserved plane
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open Filter Bornology Entropy Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {U : Set ℂ} {a d : ℝ} {x : Site} {V A : Finset Site}

/-- Every unobserved time-zero site is outside a fixed neighborhood. -/
def Covered (U : Set ℂ) (a d : ℝ) (A : Finset Site) : Prop :=
  (∀ x ∈ A, x 0 = 0) ∧ ∀ y : Site, y 0 = 0 →
    latticePoint a y ∈ Metric.thickening d (lift '' U) → y ∈ A

theorem lift_norm (z : ℂ) : ‖lift z‖ ≤ ‖z‖ := by
  have h := lift_distance z 0
  simpa [show lift 0 = 0 by ext i; fin_cases i <;> simp [lift]] using h

theorem point_radius (ha : 0 < a) (x : Site) :
    ‖latticePoint a x‖ = a * (latticeRadius x : ℝ) := by
  have h := Observation.site_distance ha x 0
  simpa [show latticePoint a 0 = 0 by ext i; simp [latticePoint]] using h

theorem Covered.clearance (hh : Covered U a d A) (ha : 0 < a) (hd : 0 < d)
    (hx : latticePoint a x ∈ Metric.thickening (d / 2) (lift '' U))
    (y : Site) (hy : y 0 = 0) (he : y ∉ A) :
    gap a d ≤ latticeRadius (y - x) := by
  obtain ⟨z, hz, ht⟩ := Metric.mem_thickening_iff.mp hx
  have h₁ : d ≤ dist (latticePoint a y) z := le_of_not_gt fun h =>
    he (hh.2 y hy (Metric.mem_thickening_iff.mpr ⟨z, hz, h⟩))
  have h₂ := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity : 0 ≤ (d / 16) / a))
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [← Observation.site_distance ha, gap]
  linarith only [h₁, h₂, ht, hd, dist_triangle (latticePoint a y) (latticePoint a x) z]

theorem exists_clearance_ratio (hU : IsBounded U) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ ∀ {a : ℝ}, 0 < a → a ≤ d / 64 → ∀ x : Site,
      latticePoint a x ∈ Metric.thickening (d / 2) (lift '' U) →
      latticeRadius (x - 0) ≤ k * gap a d := by
  obtain ⟨R, hR⟩ := hU.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt ((|R| + d) / (d / 32))
  have hk' : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) from lt_trans (by positivity) hk)
  refine ⟨k, hk', ?_⟩
  intro a ha hs x hx
  obtain ⟨_, ⟨z, hz, rfl⟩, ht⟩ := Metric.mem_thickening_iff.mp hx
  have h₁ := (lift_norm z).trans ((hR z hz).trans (le_abs_self _))
  have h₂ := (div_lt_iff₀ (by positivity : 0 < d / 32)).mp hk
  have h₃ := h₂.trans_le (mul_le_mul_of_nonneg_left (gap_bounds ha hd hs).1 (by positivity))
  rw [sub_zero]
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [← point_radius ha, Nat.cast_mul, mul_left_comm]
  have h₄ := dist_triangle (latticePoint a x) (lift z) 0
  rw [dist_zero_right, dist_zero_right] at h₄
  linarith only [h₁, h₃, ht, hd, h₄]

end UniqueCFT.Narrow.Germ
end
