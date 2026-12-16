module

public import UniqueCFT.Conformal.Deformation.PartitionCost
public import UniqueCFT.Conformal.Deformation.WindowScale

/-! A uniform coefficient for one logarithmic change in a fixed
refinement. The microscopic grid, layer and physical window do not
enter this coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Probe Collision

/-- Three coordinate directions, Jacobian bound eight and magnetic
weights in a fixed bounded range give the same loss for the two path types. -/
def patchLogCostWith (δ W : ℝ) (k : ℕ) (s : Regime) (C : ℝ) : ℝ :=
  logMomentFactor δ (1 + 2) *
    (Real.sqrt (2 * (1 + kernelFactor s 3) / (1 - (2 * W) ^ 2 * kernelRatio s 8 C)) *
      (W * refinementCost k)) ^ (1 - δ)

theorem refinementCost_nonneg (k : ℕ) : 0 ≤ refinementCost k := by
  have := zero_lt_one.trans_le overlapBound_ge_one
  unfold refinementCost
  positivity

theorem patchLogCostWith_nonneg {δ W : ℝ} (hδ' : δ < 1) (hW : 0 ≤ W) (k : ℕ) (s : Regime) (C : ℝ) :
    0 ≤ patchLogCostWith δ W k s C :=
  mul_nonneg (logMomentFactor_nonneg hδ' _) (Real.rpow_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hW (refinementCost_nonneg k))) _)

/-- Uniformly extract the physical displacement after the kernel
estimate has been applied. -/
theorem patchLogCostWith_bound {δ H h W : ℝ} (hδ' : δ < 1) (hW : 0 ≤ W) (k : ℕ) (s : Regime) (C : ℝ)
    (hH : 0 ≤ H) (hle : H ≤ W * refinementCost k * h) (hh : 0 ≤ h) :
    logMomentFactor δ (1 + 2) *
      (Real.sqrt (2 * (1 + kernelFactor s 3) / (1 - (2 * W) ^ 2 * kernelRatio s 8 C)) *
        H) ^ (1 - δ) ≤ patchLogCostWith δ W k s C * h ^ (1 - δ) := by
  rw [patchLogCostWith, mul_assoc (logMomentFactor _ _), ← Real.mul_rpow
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hW (refinementCost_nonneg k))) hh,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg (Real.sqrt_nonneg _) hH)
    (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)) (sub_nonneg.mpr hδ'.le))
    (logMomentFactor_nonneg hδ' _)

end UniqueCFT.Observation.Deformation
end
