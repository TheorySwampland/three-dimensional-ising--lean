module

public import StressTensor.Unitarity.Finite.Band
public import StressTensor.Unitarity.Turn.Derivative
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Specialization to the primary radial representation. The parameter
used by turn is half the physical angle. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem velocity_of_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ → E →ₗᵢ[ℝ] E) (hadd : ∀ s t u, U (s+t) u = U s (U t u))
    {u v : E} (h : HasDerivAt (fun s => U s u) v 0) (t : ℝ) :
    HasDerivAt (fun s => U s u) (U t v) t := by
  have ht : HasDerivAt (fun s => U t (U s u)) (U t v) (t-t) := by
    rw [sub_self]
    exact (U t).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [← hadd, add_sub_cancel] using ht.comp_sub_const t t

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {i j : Fin 3}

theorem prim_angle_add (hij : i ≠ j) (s t : ℝ) (u : prim hμ hcf.1 d) :
    primTurn hμ hcf d i j ((s+t)/2) u =
      primTurn hμ hcf d i j (s/2) (primTurn hμ hcf d i j (t/2) u) := by
  rw [add_div]
  exact Subtype.ext (turn_add hμ hij _ _ _)

theorem prim_angle_period (i j : Fin 3) (u : prim hμ hcf.1 d) :
    primTurn hμ hcf d i j (2*π/2) u = u := by
  apply Subtype.ext
  rw [primTurn_val, mul_div_cancel_left₀ _ two_ne_zero, turn_apply, planeNormal,
    Real.cos_pi, Real.sin_pi, zero_smul, sub_zero,
    reflect_normal_smul hμ _ (by norm_num : (-1 : ℝ) ≠ 0)]
  exact reflect_twice hμ _ _

private theorem half_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (hf : HasDerivAt f ((2:ℝ) • v) 0) :
    HasDerivAt (fun t : ℝ => f (t / 2)) v 0 := by
  have h := hf.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).div_const 2) (zero_div (2:ℝ)).symm
  simpa only [Function.comp_def, smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using h

theorem prim_angle_deriv (hij : i ≠ j) (u : prim hμ hcf.1 d) :
    HasDerivAt (fun t => primTurn hμ hcf d i j (t / 2) u) (J hμ hcf d i j u) 0 :=
  half_angle (fun s => primTurn hμ hcf d i j s u) (J hμ hcf d i j u) (J_deriv_prim hμ hcf hij u)

end StressTensor.Unitarity
end
