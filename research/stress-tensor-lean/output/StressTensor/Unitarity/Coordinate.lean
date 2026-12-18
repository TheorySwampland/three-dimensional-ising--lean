module

public import StressTensor.Unitarity.Contract
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The parity of the shear fixes the action of the time reflection.
Its effect on each generator follows from its effect on the first
descendant in an axis direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {i j : Fin 3}

private def sign (i : Fin 3) : ℝ := if i = 0 then -1 else 1

private theorem mirror_e (i : Fin 3) :
    (mirror (axis 0)).motion (axis i) = sign i • axis i := by
  funext k
  rw [mirror_axis]
  by_cases h : k = i
  · subst k
    simp [sign]
  simp [axis_other (Ne.symm h)]

private theorem householder_first : householder (axis 0) = Matrix.diagonal sign := by
  ext i j
  rw [householder, axis_sqLength]
  fin_cases i <;> fin_cases j <;>
    norm_num [axis, Matrix.one_apply, sign, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      Pi.single_apply]

private def reversal (d : ℝ) : prim hμ hcf.1 d →ₗᵢ[ℝ] prim hμ hcf.1 d where
  toFun x := ⟨reflect hμ (axis 0) x.val,
    (prim_primary hμ hcf.1 d x).reflect_primary hμ (axis 0)⟩
  map_add' x y := Subtype.ext (map_add (reflect hμ (axis 0)) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (reflect hμ (axis 0)) c x.val)
  norm_map' x := (reflect hμ (axis 0)).norm_map x.val

private theorem rev_twice (v : prim hμ hcf.1 d) :
    reversal hμ hcf d (reversal hμ hcf d v) = v :=
  Subtype.ext (reflect_twice hμ (axis 0) v.val)

private theorem rev_descendant (i : Fin 3) (v : prim hμ hcf.1 d) :
    reflect hμ (axis 0) (descendant hμ hcf.1 d (axis i) (reversal hμ hcf d v).val) =
      sign i • descendant hμ hcf.1 d (axis i) v.val := by
  change reflect hμ (axis 0) (descendant hμ hcf.1 d (axis i) (reflect hμ (axis 0) v.val)) = _
  rw [reflect_descendant, reflect_twice, mirror_e,
    descendant_smul_direction hμ hcf (prim_primary hμ hcf.1 d v).mode]

private theorem rev_pair (hij : i ≠ j) (u v : prim hμ hcf.1 d) :
    ⟪reversal hμ hcf d u, J hμ hcf d i j (reversal hμ hcf d v)⟫ =
      (sign i * sign j) * ⟪u, J hμ hcf d i j v⟫ := by
  have hl (r : ℝ) (x y : Space μ) : ⟪r • x, y⟫ = r * ⟪x,y⟫ := real_inner_smul_left x y r
  have hr (r : ℝ) (x y : Space μ) : ⟪x, r • y⟫ = r * ⟪x,y⟫ := real_inner_smul_right x y r
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_left_comm (2:ℝ) (sign i * sign j), ← J_pair hμ hcf hij, ← J_pair hμ hcf hij,
    ← (reflect hμ (axis 0)).inner_map_map, rev_descendant, rev_descendant,
    hl, hr]
  ring

private theorem rev_J (hij : i ≠ j) (v : prim hμ hcf.1 d) :
    reversal hμ hcf d (J hμ hcf d i j v) =
      (sign i * sign j) • J hμ hcf d i j (reversal hμ hcf d v) := by
  refine ext_inner_left ℝ fun u => ?_
  have he := rev_pair hμ hcf hij u (reversal hμ hcf d v)
  rw [rev_twice] at he
  have hr (r : ℝ) (x y : prim hμ hcf.1 d) : ⟪x, r • y⟫ = r * ⟪x,y⟫ := real_inner_smul_right x y r
  have hm (x y : prim hμ hcf.1 d) :
      ⟪reversal hμ hcf d x,reversal hμ hcf d y⟫ = ⟪x,y⟫ :=
    (reflect hμ (axis 0)).inner_map_map x.val y.val
  rw [hr, ← he, ← hm u (reversal hμ hcf d (J hμ hcf d i j v)), rev_twice]

private theorem rev_tensor_of {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) (R : E →ₗᵢ[ℝ] E) (u : E) (h₀ : R u = -u)
    (hx : ∀ v, R (A.X v) = (sign 0 * sign 1) • A.X (R v))
    (hy : ∀ v, R (A.Y v) = (sign 0 * sign 2) • A.Y (R v))
    (hz : ∀ v, R (A.Z v) = (sign 1 * sign 2) • A.Z (R v)) (i j : Fin 3) :
    R (A.tensor u i j) = (sign i * sign j) • A.tensor u i j := by
  fin_cases i <;> fin_cases j <;> norm_num [Angular.tensor, hx, hy, hz, h₀, sign]

private theorem rev_tensor (u : prim hμ hcf.1 3) (h : Shear.Sector hμ u.val) (i j : Fin 3) :
    reversal hμ hcf 3 ((rotations hμ hcf 3).tensor u i j) =
      (sign i * sign j) • (rotations hμ hcf 3).tensor u i j := by
  have h₀ : reversal hμ hcf 3 u = -u := Subtype.ext h.first
  have hx := rev_J hμ hcf (d := 3) (by decide : (0:Fin 3) ≠ 1)
  have hy := rev_J hμ hcf (d := 3) (by decide : (0:Fin 3) ≠ 2)
  have hz := rev_J hμ hcf (d := 3) (by decide : (1:Fin 3) ≠ 2)
  exact rev_tensor_of (rotations hμ hcf 3) _ u h₀ hx hy hz i j

theorem shearTensor_reflect (u : prim hμ hcf.1 3) (h : Shear.Sector hμ u.val) (i j : Fin 3) :
    reflect hμ (axis 0) (shearTensor hμ hcf u i j) =
      ((if i = 0 then -1 else 1) * (if j = 0 then -1 else 1) : ℝ) • shearTensor hμ hcf u i j :=
  congrArg Subtype.val (rev_tensor hμ hcf u h i j)

theorem contractTensor_reflect (u : prim hμ hcf.1 3) (h : Shear.Sector hμ u.val)
    (A : Tensor) :
    contractTensor hμ hcf u (transform (householder (axis 0)) A) =
      reflect hμ (axis 0) (contractTensor hμ hcf u A) := by
  rw [contractTensor_apply, contractTensor_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transform, householder_first, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, map_smul, shearTensor_reflect hμ hcf u h, smul_smul]
  unfold sign
  rw [mul_assoc, mul_left_comm]

end StressTensor.Unitarity
end
