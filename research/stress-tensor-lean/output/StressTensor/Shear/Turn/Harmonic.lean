module

public import StressTensor.Unitarity.Turn.Derivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Integrating the physical angular generator in a two-dimensional orbit.
The parameter of turn is half the rotation angle. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open Real UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {i j : Fin 3}

theorem turn_deriv (hij : i ≠ j) (u : prim hμ hcf.1 d) (t : ℝ) :
    HasDerivAt (fun s => turn hμ i j s u.val)
      ((2 : ℝ) • turn hμ i j t (J hμ hcf d i j u).val) t := by
  have h := (J_deriv hμ hcf hij u).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [one_smul] at h
  have hv := (turn hμ i j t).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  have he (s : ℝ) : turn hμ i j t (turn hμ i j (s-t) u.val) = turn hμ i j s u.val := by
    rw [← turn_add hμ hij,add_sub_cancel]
  simpa only [Function.comp_def,LinearIsometry.coe_toContinuousLinearMap,map_smul,he] using hv

private theorem harmonic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : ℝ → E)
    (b : ℝ) (hf : ∀ t, HasDerivAt f (b • g t) t) (hg : ∀ t, HasDerivAt g (-b • f t) t)
    (t : ℝ) :
    cos (b*t) • f t - sin (b*t) • g t = f 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r => cos (b*r) • f r - sin (b*r) • g r) 0 s := by
    have h : HasDerivAt (fun r : ℝ => b*r) b s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul b
    convert (h.cos.smul (hf s)).sub (h.sin.smul (hg s)) using 1
    module
  simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

theorem turn_pair (hij : i ≠ j) (u v : prim hμ hcf.1 d) {b : ℝ}
    (hu : J hμ hcf d i j u = b • v) (hv : J hμ hcf d i j v = -b • u) (t : ℝ) :
    turn hμ i j t u.val = cos (2*b*t) • u.val + sin (2*b*t) • v.val := by
  have h := harmonic (fun r => turn hμ i j r u.val) (fun r => turn hμ i j r v.val) (2*b)
  have h₁ (s : ℝ) : HasDerivAt (fun r => turn hμ i j r u.val) ((2*b) • turn hμ i j s v.val) s := by
    simpa only [hu,Submodule.coe_smul_of_tower,map_smul,smul_smul] using turn_deriv hμ hcf hij u s
  have h₂ (s : ℝ) : HasDerivAt (fun r => turn hμ i j r v.val) (-(2*b) • turn hμ i j s u.val) s := by
    simpa only [hv,Submodule.coe_smul_of_tower,map_smul,smul_smul,mul_neg] using turn_deriv hμ hcf hij v s
  have he := congrArg (turn hμ i j t) (h h₁ h₂ (-t))
  rw [map_sub,map_smul,map_smul,← turn_add hμ hij,← turn_add hμ hij,
    add_neg_cancel,turn_zero,turn_zero,mul_neg,Real.cos_neg,Real.sin_neg,neg_smul (sin (2*b*t)) v.val,
    sub_neg_eq_add] at he
  exact he.symm

end StressTensor.Shear
end
