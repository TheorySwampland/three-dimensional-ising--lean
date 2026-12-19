module

public import StressTensor.IsingIII.Strain.Basic
public import StressTensor.IsingIII.WardCharge.Parts
import UniqueCFT.Analysis.Newton
import UniqueCFT.Conformal.Flow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! The two-point Ward action at arbitrary distinct positions. The
overall normalization cancels from the rate of change. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Strain

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (contDiffAt_radius_sub partial_radius_sub radius_sub_pos isOpen_distinct_config)
open scoped Topology ContDiff

variable {Δ b : ℝ} {K : CorrelationKernel} {y : Config 2 2}

private theorem radius_direction {x : Point 2} (hx : x ≠ 0) (u : Point 2) :
    fderiv ℝ radius x u = (u ⬝ᵥ x) / radius x := by
  have hd (i : Fin 3) : fderiv ℝ radius x (Pi.single i 1) = x i / radius x := by
    simpa only [Pi.zero_apply, sub_zero] using partial_radius_sub hx i
  have hu : u = ∑ i : Fin 3, u i • (Pi.single i 1 : Point 2) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Finset.univ_sum_single u).symm
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul, hd, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem kernel_value (hk : Lower.PairPower K Δ b) (hy : Function.Injective y) :
    K 2 y = radius (y 0 - y 1) ^ (-2 * Δ) * b := by
  have he : y = ![y 0, y 1] := by funext i; fin_cases i <;> rfl
  exact (congrArg (K 2) he).trans (hk _ _ (hy.ne (by decide)))

theorem kernel_pos (hk : Lower.PairPower K Δ b) (hb : 0 < b) (hy : Function.Injective y) :
    0 < K 2 y := by
  rw [kernel_value hk hy]
  exact mul_pos (Real.rpow_pos_of_pos (radius_sub_pos (hy.ne (by decide))) _) hb

private theorem kernel_derivative (hk : Lower.PairPower K Δ b)
    (hy : Function.Injective y) (u : Config 2 2) :
    fderiv ℝ (K 2) y u =
      (-2 * Δ) * (((u 0 - u 1) ⬝ᵥ (y 0 - y 1)) / radius (y 0 - y 1) ^ 2) * K 2 y := by
  have hnear : K 2 =ᶠ[𝓝 y] fun q => radius (q 0 - q 1) ^ (-2 * Δ) * b := by
    filter_upwards [(isOpen_distinct_config 2).mem_nhds hy] with q hq
    exact kernel_value hk hq
  have hn : y 0 ≠ y 1 := hy.ne (by decide)
  have hp := radius_sub_pos hn
  have hr : ContDiffAt ℝ ∞ radius (y 0 - y 1) := by
    simpa only [sub_zero] using contDiffAt_radius_sub (sub_ne_zero.mpr hn)
  have hd := (hr.differentiableAt (by simp)).hasFDerivAt.comp y
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 y).fun_sub (hasFDerivAt_apply 1 y))
  have hpow := (hd.rpow_const (p := -2 * Δ) (Or.inl hp.ne')).mul_const b
  simp only [Function.comp_def] at hpow
  rw [hnear.fderiv_eq, hpow.fderiv, kernel_value hk hy]
  change b * ((-2 * Δ * radius (y 0 - y 1) ^ (-2 * Δ - 1)) *
    fderiv ℝ radius (y 0 - y 1) (u 0 - u 1)) = _
  rw [radius_direction (sub_ne_zero.mpr hn), Real.rpow_sub_one hp.ne']
  ring

/-- The derivative uses the relative velocity. Both weight terms in the
Ward action contribute to the divergence correction. -/
theorem action_eq_rate (hk : Lower.PairPower K Δ b) (hy : Function.Injective y)
    (v : Fin 3 → RealTest) :
    WardCharge.action Δ v (K 2) y = rate Δ v (y 0) (y 1) * K 2 y := by
  rw [WardCharge.action, kernel_derivative hk hy, Fin.sum_univ_two, rate, add_mul]
  rfl

end StressTensor.IsingIII.Strain
end
