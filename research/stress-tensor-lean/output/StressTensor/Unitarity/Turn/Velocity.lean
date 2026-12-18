module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! In finite dimension, derivatives of all matrix coefficients of a
path of linear isometries give a skew infinitesimal generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem differentiable_of_inner [FiniteDimensional ℝ E] {f : ℝ → E}
    (h : ∀ u : E, DifferentiableAt ℝ (fun t => ⟪u, f t⟫) 0) :
    DifferentiableAt ℝ f 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hf : DifferentiableAt ℝ (fun t => ∑ i, ⟪b i, f t⟫ • b i) 0 :=
    DifferentiableAt.fun_sum fun i _ => (h (b i)).smul (differentiableAt_const _)
  simpa only [b.sum_repr'] using hf

theorem generator_exists [FiniteDimensional ℝ E] (U : ℝ → E →ₗᵢ[ℝ] E)
    (h0 : ∀ x, U 0 x = x)
    (h : ∀ x y : E, DifferentiableAt ℝ (fun t => ⟪x, U t y⟫) 0) :
    ∃ J : E →ₗ[ℝ] E, (∀ x, HasDerivAt (fun t => U t x) ((2:ℝ) • J x) 0) ∧
      ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫ := by
  have hU (x : E) : DifferentiableAt ℝ (fun t => U t x) 0 :=
    differentiable_of_inner fun y => h y x
  let T : E →ₗ[ℝ] E := {
    toFun := fun x => deriv (fun t => U t x) 0
    map_add' := fun x y => by
      simp only [map_add]
      exact deriv_fun_add (hU x) (hU y)
    map_smul' := fun c x => by
      simp only [map_smul, RingHom.id_apply]
      exact deriv_fun_const_smul c (hU x) }
  let J := (2:ℝ)⁻¹ • T
  have hd (x : E) : HasDerivAt (fun t => U t x) ((2:ℝ) • J x) 0 := by
    simp only [J, LinearMap.smul_apply, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact (hU x).hasDerivAt
  refine ⟨J, hd, fun x y => ?_⟩
  have ht := (hd x).inner ℝ (hd y)
  simp only [LinearIsometry.inner_map_map, h0, real_inner_smul_left, real_inner_smul_right] at ht
  have he := ht.unique (hasDerivAt_const (0 : ℝ) ⟪x, y⟫)
  linarith only [he]

end StressTensor.Unitarity
end
