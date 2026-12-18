module

public import StressTensor.Unitarity.Basic
public import UniqueCFT.Conformal.Radial.TurnKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! A regular coordinate for the rotation kernel near the identity.
Keep the second insertion fixed at radius 1/8 and vary the first by
8 tan t. This works on both sides of zero and at arbitrary energy. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Filter Real UniqueCFT UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ} {i j : Fin 3}

private theorem radial_turn_kernel (hu : Primary hμ hcf.1 d u)
    (hv : Primary hμ hcf.1 d v) (hij : i ≠ j) {t : ℝ} (hc : cos t ≠ 0)
    (ht : radius ((8 * tan t) • axis i) < 1/4) :
    ⟪fieldAt hμ hcf.1 d u ((8 * tan t) • axis i),
       fieldAt hμ hcf.1 d v ((1/8 : ℝ) • axis j)⟫ =
      (1 + (tan t)^2)^(-d) * ⟪u, turn hμ i j t v⟫ := by
  have hr : (0 : ℝ) < 1/8 := by norm_num
  have hy : radius ((1/8 : ℝ) • axis j) < 1/4 := by
    rw [radius_axis_smul j hr]
    norm_num
  have he : specialDenom ((8 * tan t) • axis i) ((1/8 : ℝ) • axis j) = 1 + (tan t)^2 := by
    rw [specialDenom, sqLength_smul, sqLength_smul, axis_sqLength, axis_sqLength,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_axis, axis_other hij]
    ring
  have hn : Kelvin.inv ((1/8 : ℝ) • axis j) - (8 * tan t) • axis i =
      (8 : ℝ) • (axis j - tan t • axis i) := by
    rw [Kelvin.inv, radius_axis_smul j hr, smul_smul, smul_sub, smul_smul]
    norm_num
  rw [primary_kernel hμ hcf hu hv ht hy (axis_smul_ne j hr), he, hn,
    reflect_normal_smul hμ _ (by norm_num : (8:ℝ) ≠ 0),
    reflect_normal_smul hμ _ hr.ne', turn_apply, reflect_planeNormal hc]

theorem turn_inner_differentiable (hu : Primary hμ hcf.1 d u)
    (hv : Primary hμ hcf.1 d v) (hij : i ≠ j) :
    DifferentiableAt ℝ (fun t : ℝ => ⟪u, turn hμ i j t v⟫) 0 := by
  have ht : DifferentiableAt ℝ tan 0 := Real.differentiableAt_tan.mpr (by simp)
  have hs : DifferentiableAt ℝ (fun t => 8 * tan t) 0 := ht.const_mul _
  have hline : DifferentiableAt ℝ
      (fun x : ℝ => fieldAt hμ hcf.1 d u (x • axis i)) (8 * tan 0) := by
    simpa only [tan_zero, mul_zero] using (fieldAt_line_deriv hμ hcf hu.mode (axis i)).differentiableAt
  have hm : DifferentiableAt ℝ (fun t : ℝ =>
      ⟪fieldAt hμ hcf.1 d u ((8 * tan t) • axis i),
        fieldAt hμ hcf.1 d v ((1/8 : ℝ) • axis j)⟫) 0 :=
    (hline.comp 0 hs).inner ℝ (differentiableAt_const _)
  have hd : DifferentiableAt ℝ (fun t : ℝ => (1 + (tan t)^2)^(-d)) 0 :=
    (differentiableAt_const _ |>.add (ht.pow 2)).rpow_const (Or.inl (by norm_num))
  have hpos (t : ℝ) : (1 + (tan t)^2)^(-d) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hsmall : ContinuousAt (fun t : ℝ => radius ((8 * tan t) • axis i)) 0 := by
    have hc : Continuous radius := by unfold radius; fun_prop
    exact hc.continuousAt.comp (hs.continuousAt.smul continuousAt_const)
  refine (hm.div hd (hpos 0)).congr_of_eventuallyEq ?_
  filter_upwards [hsmall.eventually (gt_mem_nhds (show radius ((8 * tan 0) • axis i) < 1/4 by
    norm_num [radius])), Real.continuous_cos.continuousAt.eventually_ne
      (show cos 0 ≠ 0 by simp)] with t h₁ h₂
  rw [Pi.div_apply, radial_turn_kernel hμ hcf hu hv hij h₂ h₁, mul_div_cancel_left₀ _ (hpos t)]

end StressTensor.Unitarity
end
