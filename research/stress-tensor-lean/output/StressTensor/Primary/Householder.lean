module

public import StressTensor.Primary.Frame.Derivative
public import StressTensor.Unitarity.Coordinate
import StressTensor.Shear.Turn.Harmonic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basis

/-! Every spin-two shear vector transforms covariantly under all Householder
reflections. The finite rotation identity follows by differentiating a
contraction along the whole orbit, with the inverse rotation on states. -/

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

variable (hcf : IsConformalField μ Δ) (u : prim hμ hcf.1 3) (h : Shear.Sector hμ u.val)

private theorem map_slot (k : Fin 3) (T : Space μ →ₗᵢ[ℝ] Space μ)
    (V : Fin 3 → prim hμ hcf.1 3) :
    T (slot i j k V).val = slot i j k (fun r => T (V r).val) := by
  unfold slot
  split
  · rfl
  split
  · exact map_neg _ _
  exact map_zero _

include h

private theorem component_deriv (hij : i < j) (k l : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => turn hμ i j (-s) (shearTensor hμ hcf u k l))
      ((-2:ℝ) • (slot i j k (fun r => turn hμ i j (-t) (shearTensor hμ hcf u r l)) +
        slot i j l (fun r => turn hμ i j (-t) (shearTensor hμ hcf u k r)))) t := by
  have hd := (Shear.turn_deriv hμ hcf hij.ne ((rotations hμ hcf 3).tensor u k l) (-t)).scomp
    t (hasDerivAt_id' t).neg
  rw [rotation_action hμ hcf u h le_rfl i j k l hij, Submodule.coe_add, map_add,
    map_slot hμ hcf, map_slot hμ hcf, smul_smul, neg_one_mul] at hd
  exact hd

private theorem constant (hij : i < j) (x y : Point 2) (t : ℝ) :
    turn hμ i j (-t) (contractTensor hμ hcf u
      (vecMulVec (planeTurn i j t x) (planeTurn i j t y))) =
      contractTensor hμ hcf u (vecMulVec x y) := by
  let F (a : ℝ) := turn hμ i j (-a) (contractTensor hμ hcf u
    (vecMulVec (planeTurn i j a x) (planeTurn i j a y)))
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    have hd' := double_sum_deriv hij x y
      (fun a k l => turn hμ i j (-a) (shearTensor hμ hcf u k l)) s
      (fun k l => component_deriv hμ hcf u h hij k l s)
    simpa only [F,contractTensor_apply,vecMulVec_apply,map_sum,map_smul] using hd'
  have h₁ := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h₀ (z : Point 2) : planeTurn i j 0 z = z := by simp [planeTurn,planeNormal]
  simpa only [F,h₀,neg_zero,turn_zero] using h₁

theorem turn_dyad (hij : i < j) (t : ℝ) (x y : Point 2) :
    contractTensor hμ hcf u (transform (rotation i j t) (vecMulVec x y)) =
      turn hμ i j t (contractTensor hμ hcf u (vecMulVec x y)) := by
  have ht := congrArg (turn hμ i j t) (constant hμ hcf u h hij x y t)
  rw [← turn_add hμ hij.ne, add_neg_cancel, turn_zero] at ht
  rw [transform,mul_vecMulVec,vecMulVec_mul, vecMul_transpose, rotation_apply, rotation_apply]
  exact ht

theorem contract_turn (i j : Fin 3) (hij : i < j) (t : ℝ) (A : Tensor) :
    contractTensor hμ hcf u (transform (rotation i j t) A) =
      turn hμ i j t (contractTensor hμ hcf u A) := by
  induction A using Matrix.induction_on with
  | h_add A B hA hB =>
    rw [transform,mul_add,add_mul,map_add,map_add, map_add]
    exact congrArg₂ (· + ·) hA hB
  | h_std_basis k l c =>
    have he : Matrix.single k l c = c • Matrix.single k l (1:ℝ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he, Matrix.single_eq_single_vecMulVec_single]
    have ht (Q B : Tensor) : transform Q (c • B) = c • transform Q B := by
      rw [transform,transform,Matrix.mul_smul,Matrix.smul_mul]
    rw [ht,map_smul,map_smul,map_smul,turn_dyad hμ hcf u h hij]

theorem contract_reflect (w : Point 2) (A : Tensor) :
    contractTensor hμ hcf u (transform (householder w) A) =
      reflect hμ w (contractTensor hμ hcf u A) :=
  reflects_all hμ _ (contractTensor_reflect hμ hcf u h)
    (contract_turn hμ hcf u h) w A

end StressTensor.Primary.Frame
end
