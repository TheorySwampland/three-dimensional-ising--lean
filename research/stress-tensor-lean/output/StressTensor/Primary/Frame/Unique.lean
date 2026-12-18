module

public import StressTensor.Primary.Householder
import StressTensor.TwoPoint.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A reflected symmetric reading is determined on the traceless subspace
by one off-diagonal component. Its remaining scalar term is explicit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Frame

open Real Matrix QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint (transform_comp transform_cancel transform_id reflection_rotate)

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    {i j : Fin 3}

open StressTensor.Unitarity
open UniqueCFT (radius_sq_eq_dotProduct)
open scoped RealInnerProductSpace

theorem shear_trace {e f : Point 2} (he : radius e = 1) (hf : radius f = 1) :
    (shear e f).trace = 0 := by
  rw [shear,trace_sub,trace_vecMulVec,trace_vecMulVec,← radius_sq_eq_dotProduct,
    ← radius_sq_eq_dotProduct,he,hf,sub_self]

private theorem scalar_part (L : Tensor →ₗ[ℝ] ℝ) (hs : ∀ A, L A.transpose = L A)
    (hd : ∀ e f : Point 2, radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 → L (shear e f) = 0)
    (A : Tensor) : L A = A.trace / 3 * L 1 := by
  let D : Tensor →ₗ[ℝ] ℝ := {
    toFun B := L B - B.trace / 3 * L 1
    map_add' B C := by rw [map_add,trace_add]; ring
    map_smul' c B := by simp only [map_smul,trace_smul,RingHom.id_apply,smul_eq_mul]; ring
  }
  have h₁ : D 1 = 0 := by
    change L 1 - (1:Tensor).trace / 3 * L 1 = 0
    norm_num [trace_one]
  have hz (e : Point 2) (he : radius e = 1) : D (vecMulVec e e) = 0 := by
    apply normal_zero D h₁ he
    intro f hf h
    change L (shear e f) - (shear e f).trace / 3 * L 1 = 0
    rw [hd e f he hf h, shear_trace he hf, zero_div, zero_mul, sub_zero]
  have htr : D A.transpose = D A := by
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hs,trace_transpose]
  have hsym : (A + A.transpose).IsSymm := by
    show (A+A.transpose).transpose = _
    rw [transpose_add,transpose_transpose,add_comm]
  have hB := TwoPoint.vanish_of_unit_dyad D (map_add _) (fun c B => map_smul _ c B) hz _ hsym
  rw [map_add,htr] at hB
  exact sub_eq_zero.mp (show D A = 0 by linarith)

theorem one_component (W : Tensor →ₗ[ℝ] Space μ)
    (hW : ∀ w A, W (transform (householder w) A) = reflect hμ w (W A))
    (hs : ∀ A, W A.transpose = W A) (hu : W (Matrix.single 0 1 1) = 0)
    (A : Tensor) : W A = (A.trace / 3) • W 1 := by
  have hd (e f : Point 2) (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
      W (shear e f) = 0 := by
    refine propagate (P := fun x y => W (shear x y) = 0) ?_ ?_ he hf hd
    · intro w x y _ _ _ h
      rw [mirror_motion, mirror_motion, ← transform_shear, hW, h, map_zero]
    · rw [shear_eq,map_add,← transpose_single 0 1 (1:ℝ),hs,hu,add_zero]
  apply ext_inner_left ℝ
  intro z
  have T := scalar_part ((innerSL ℝ z).toLinearMap.comp W)
    (fun B => congrArg (innerSL ℝ z) (hs B)) (fun e f he hf h => by
      simp only [LinearMap.comp_apply, hd e f he hf h, map_zero]) A
  exact T.trans (real_inner_smul_right z (W 1) (A.trace / 3)).symm

variable (hcf : IsConformalField μ Δ) (u : prim hμ hcf.1 3) (h : Shear.Sector hμ u.val)
    (W : Tensor →ₗ[ℝ] Space μ)
    (hW : ∀ w A, W (transform (householder w) A) = reflect hμ w (W A))
    (hs : ∀ A, W A.transpose = W A) (hu : W (Matrix.single 0 1 1) = u.val)

include h hW hs hu

theorem trace_part (A : Tensor) :
    W A = contractTensor hμ hcf u A + (A.trace / 3) • W 1 := by
  have he := one_component hμ (W - contractTensor hμ hcf u)
    (fun w B => by rw [LinearMap.sub_apply, LinearMap.sub_apply, hW,
      contract_reflect hμ hcf u h, map_sub])
    (fun B => by rw [LinearMap.sub_apply,LinearMap.sub_apply,hs,contractTensor_transpose])
    (by rw [LinearMap.sub_apply,hu,contractTensor_single,one_smul]; exact sub_self _) A
  rw [LinearMap.sub_apply,LinearMap.sub_apply,contractTensor_one,sub_zero] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem eq_on_traceless (A : Tensor) (ha : A.trace = 0) :
    W A = contractTensor hμ hcf u A := by
  rw [trace_part hμ hcf u h W hW hs hu, ha, zero_div, zero_smul, add_zero]

theorem eq_of_traceless (h₁ : W 1 = 0) : W = contractTensor hμ hcf u := by
  apply LinearMap.ext
  intro A
  rw [trace_part hμ hcf u h W hW hs hu, h₁, smul_zero, add_zero]

end StressTensor.Primary.Frame
end
