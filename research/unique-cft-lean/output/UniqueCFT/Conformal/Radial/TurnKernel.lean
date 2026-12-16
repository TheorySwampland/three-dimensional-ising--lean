module

public import UniqueCFT.Conformal.Radial.TurnScalar
public import UniqueCFT.Conformal.Radial.PrimaryKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Diagonal and transverse specializations of the primary kernel.
For the transverse pair the tangent of the half-angle is exactly the
squared displacement of either insertion from the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Real QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ} {i j : Fin 3}

theorem radius_axis_smul (i : Fin 3) (hr : 0 < r) : radius (r • axis i) = r := by
  rw [radius_scale hr,radius_axis,mul_one]

theorem axis_smul_ne (i : Fin 3) (hr : 0 < r) : r • axis i ≠ 0 := by
  intro h
  have he := congrFun h i
  simp only [Pi.smul_apply,axis_self,smul_eq_mul,mul_one,Pi.zero_apply] at he
  exact hr.ne' he

private theorem along_axis (i : Fin 3) (hr : 0 < r) :
    Kelvin.inv (r • axis i) = r⁻¹ • axis i := by
  rw [Kelvin.inv,radius_axis_smul i hr,smul_smul,
    show (r^2)⁻¹*r = r⁻¹ by field_simp]

theorem primary_diagonal (hu : Primary hμ hcf.1 d u) (i : Fin 3)
    (hr : 0 < r) (hr' : r < 1/4) :
    ‖fieldAt hμ hcf.1 d u (r • axis i)‖^2 = ((1-r^2)^2)^(-d) * ‖u‖^2 := by
  have hh : radius (r • axis i) < 1/4 := (radius_axis_smul i hr).trans_lt hr'
  have hn : r⁻¹-r ≠ 0 := by
    apply sub_ne_zero.mpr
    apply ne_of_gt
    rw [← one_div,lt_div_iff₀ hr]
    nlinarith only [hr,hr']
  have he : specialDenom (r • axis i) (r • axis i) = (1-r^2)^2 := by
    rw [specialDenom,show (r • axis i) ⬝ᵥ (r • axis i) = sqLength (r • axis i) by rfl,
      sqLength_smul,axis_sqLength]
    ring
  rw [← real_inner_self_eq_norm_sq,primary_kernel hμ hcf hu hu hh hh (axis_smul_ne i hr),
    he,along_axis i hr,← sub_smul,reflect_normal_smul hμ _ hn,
    reflect_normal_smul hμ _ hr.ne',reflect_twice,real_inner_self_eq_norm_sq]

theorem primary_transverse (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v)
    (hij : i ≠ j) (hr : 0 < r) (hr' : r < 1/4) {a : ℝ} (ht : tan a = r^2) :
    ⟪fieldAt hμ hcf.1 d u (r • axis i),fieldAt hμ hcf.1 d v (r • axis j)⟫ =
      (1+(r^2)^2)^(-d) * ⟪u,turn hμ i j a v⟫ := by
  have hx : radius (r • axis i) < 1/4 := (radius_axis_smul i hr).trans_lt hr'
  have hy : radius (r • axis j) < 1/4 := (radius_axis_smul j hr).trans_lt hr'
  have hc : cos a ≠ 0 := by
    intro hz
    rw [Real.tan_eq_sin_div_cos,hz,div_zero] at ht
    exact (sq_pos_of_pos hr).ne' ht.symm
  have he : specialDenom (r • axis i) (r • axis j) = 1+(r^2)^2 := by
    rw [specialDenom,sqLength_smul,sqLength_smul,axis_sqLength,axis_sqLength,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,dot_axis,axis_other hij]
    ring
  have hn : Kelvin.inv (r • axis j) - r • axis i = r⁻¹ • (axis j - tan a • axis i) := by
    rw [along_axis j hr,ht,smul_sub,smul_smul,show r⁻¹*r^2 = r by field_simp]
  rw [primary_kernel hμ hcf hu hv hx hy (axis_smul_ne j hr),he,hn,
    reflect_normal_smul hμ _ (inv_ne_zero hr.ne'),reflect_normal_smul hμ _ hr.ne',
    turn_apply,reflect_planeNormal hc]

end UniqueCFT.Radial
end
