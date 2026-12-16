module

public import UniqueCFT.Analysis.Rigidity.Ward.Equation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The directional derivative of the conformal velocity is its
stated linear part. Its quadratic growth controls the remote cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward.Velocity

open scoped ContDiff

theorem field_deriv (Y : Velocity) (x v : Position) :
    HasDerivAt (fun t : ℝ => Y.field (x+t • v)) (Y.linear x v) 0 := by
  have hu : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ : HasDerivAt (fun t : ℝ => Y.scale (x+t • v)) (-(2*(Y.b ⬝ᵥ v))) 0 := by
    convert (hasDerivAt_const_mul (-(2*(Y.b ⬝ᵥ v)))).const_add (Y.scale x) using 1
    funext t
    simp only [scale,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have h₂ : HasDerivAt (fun t : ℝ => (x+t • v) ⬝ᵥ (x+t • v)) (2*(x ⬝ᵥ v)) 0 := by
    have hq := (hasDerivAt_const_mul (v ⬝ᵥ v)).mul (hasDerivAt_id' (0:ℝ))
    have ht := ((hasDerivAt_const_mul (2*(x ⬝ᵥ v))).const_add (x ⬝ᵥ x)).add hq
    convert ht using 1
    · funext t
      simp only [dotProduct_add,dotProduct_smul,smul_dotProduct,add_dotProduct,
        dotProduct_comm v x,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
      ring
    simp
  simpa only [linear,neg_smul,sub_eq_add_neg,zero_smul,add_zero] using!
    (h₁.smul hu).add (h₂.smul_const Y.b)

theorem smooth_component (Y : Velocity) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => Y.field x i) := by
  simp only [field,scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
  fun_prop

theorem field_continuous (Y : Velocity) : Continuous Y.field :=
  continuous_pi fun i => (Y.smooth_component i).continuous

theorem component_deriv (Y : Velocity) (i : Fin 3) (x v : Position) :
    fderiv ℝ (fun z => Y.field z i) x v = Y.linear x v i := by
  have hd := (Y.smooth_component i).differentiable (by simp) x
  have ht := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  rw [one_smul] at ht
  have hu : HasDerivAt (fun t : ℝ => Y.field (x+t • v) i)
      (fderiv ℝ (fun z => Y.field z i) x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  exact hu.unique ((ContinuousLinearMap.proj i : Position →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    0 (Y.field_deriv x v))

end UniqueCFT.Rigidity.Ward.Velocity
end
