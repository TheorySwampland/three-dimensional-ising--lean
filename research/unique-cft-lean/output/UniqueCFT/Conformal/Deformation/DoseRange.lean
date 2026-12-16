module

public import UniqueCFT.Conformal.Deformation.DoseWeight

/-! Dose control for exterior reports near the active patch. Enlarging
the number of fine cells in the neighborhood only changes the minimum
refinement factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling

variable {N K k : ℕ} {p : Position} {x : Space} {Δ A : ℝ}

/-- Uniformly valid up to half the layer radius, independently of the
chosen patch refinement. -/
theorem layerDose_near (hN : 0 < N) (hk : 0 < k) (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
    (hp : p ∈ grid (k * N) K)
    (hx : ‖x - patchCenter (k * N) p‖ ≤ patchRadius p.1 / 2) :
    0 ≤ layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ∧
    layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ≤ 4 := by
  apply layerDose_bound hN K hlo hhi
  by_cases h : p.1 = 0
  · rw [patchRadius, h, Nat.zero_sub, pow_zero]
    linarith [le_max_left (1 : ℝ) ‖x‖]
  have hh := norm_sub_norm_le (patchCenter (k * N) p) x
  rw [norm_sub_rev] at hh
  linarith only [patchRadius_le_center (Nat.mul_pos hk hN) hp h, hx, hh,
    le_max_right (1 : ℝ) ‖x‖]

theorem layerDose_near_cells (hN : 0 < N) (hk : 0 < k) (hA : 2 * A ≤ k)
    (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) (hp : p ∈ grid (k * N) K)
    (hx : ‖x - patchCenter (k * N) p‖ ≤ A * width (k * N) p.1) :
    0 ≤ layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ∧
    layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ≤ 4 := by
  refine layerDose_near hN hk hlo hhi hp (hx.trans ?_)
  change A * (patchRadius p.1 / (k * N : ℕ)) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (k * N : ℕ))]
  have he : 2 * A ≤ (k * N : ℕ) :=
    hA.trans (by exact_mod_cast Nat.le_mul_of_pos_right k hN)
  linarith only [mul_le_mul_of_nonneg_right he (zero_le_one.trans (patchRadius_ge_one p.1))]

theorem layerDose_on_patch64 (hN : 0 < N) (hk : 128 ≤ k)
    (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) (hp : p ∈ grid (k * N) K)
    (hx : ‖x - patchCenter (k * N) p‖ ≤ 64 * width (k * N) p.1) :
    0 ≤ layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ∧
    layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ≤ 4 :=
  layerDose_near_cells hN (by omega) (by norm_num; exact_mod_cast hk) hlo hhi hp hx

end UniqueCFT.Observation.Deformation
end
