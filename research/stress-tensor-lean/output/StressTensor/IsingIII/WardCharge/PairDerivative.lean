module

public import StressTensor.IsingIII.WardCharge.Basic
public import StressTensor.IsingIII.WardCharge.Parts
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Dilation of two magnetic endpoints at strictly positive separation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {m : ℕ} {Δ r : ℝ} {S : Config 2 (m + 2) → ℝ}
    {v : Fin 3 → RealTest} {y : Config 2 m} {p e : Point 2}

private theorem hasDerivAt_ends (y : Config 2 m) (p e : Point 2) (r : ℝ) :
    HasDerivAt (ends y p e)
      (Fin.cons ((1 / 2 : ℝ) • e) (Fin.cons (-((1 / 2 : ℝ) • e)) (0 : Config 2 m))) r := by
  have ht := ((hasDerivAt_id' r).div_const 2).smul_const e
  refine hasDerivAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact ht.const_add p
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ht.const_sub p
    | succ j => exact hasDerivAt_const r (y j)

/-- Both endpoints move under dilation and each contributes one magnetic
weight. The derivative is taken before any pair limit. -/
theorem hasDerivAt_pair (hr : 0 < r) (hs : DifferentiableAt ℝ S (ends y p e r))
    (hv : motion v (ends y p e r) =
      Fin.cons ((r / 2) • e) (Fin.cons (-((r / 2) • e)) (0 : Config 2 m)))
    (hd : (∑ i, divergence v (ends y p e r i)) = 6) :
    HasDerivAt (fun t : ℝ => t ^ (2 * Δ) * S (ends y p e t))
      (r ^ (2 * Δ) / r * action Δ v S (ends y p e r)) r := by
  have hm : motion v (ends y p e r) =
      r • (Fin.cons ((1 / 2 : ℝ) • e) (Fin.cons (-((1 / 2 : ℝ) • e)) (0 : Config 2 m)) :
        Config 2 (m + 2)) := by
    rw [hv]
    funext i
    cases i using Fin.cases with
    | zero => simp [smul_smul, div_eq_mul_inv]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [smul_smul, div_eq_mul_inv]
      | succ j => simp
  have hk := hs.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_ends y p e r)
  have hw := Real.hasDerivAt_rpow_const (p := 2 * Δ) (Or.inl hr.ne')
  refine (hw.fun_mul hk).congr_deriv ?_
  rw [action, hm, hd, map_smul, smul_eq_mul, Real.rpow_sub_one hr.ne', Function.comp_apply]
  field_simp
  ring

end StressTensor.IsingIII.WardCharge
end
