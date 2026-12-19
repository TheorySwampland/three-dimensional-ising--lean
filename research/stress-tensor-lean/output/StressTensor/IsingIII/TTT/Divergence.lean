module

public import StressTensor.IsingIII.TTT.Linear
import NonzeroQFT.AngularDensityUniqueness

/-! At the midpoint of the axial triple, the weight is even in the displacement.
Its first derivative vanishes, so the reduced kernel inherits the middle-slot
divergence equation without a correction term. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)

variable {K : Kernel}

/-- The two moving distances have opposite first derivatives. -/
theorem weight_midpoint (v : Point 2) :
    HasDerivAt (fun t : ℝ => weight (-pole) (t • v) pole) 0 0 := by
  let f (t : ℝ) := radius (t • v - pole)
  have hf : DifferentiableAt ℝ f 0 := by
    unfold f radius
    apply DifferentiableAt.sqrt
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · norm_num [pole, Fin.sum_univ_three, Pi.single_apply]
  have hp := hf.hasDerivAt
  have hm : HasDerivAt (fun t : ℝ => f (-t)) (-(deriv f 0)) 0 := by
    have h₀ : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa using hp
    simpa only [Function.comp_def, mul_neg, mul_one] using
      h₀.comp 0 (hasDerivAt_id' (0 : ℝ)).fun_neg
  have he (t : ℝ) : radius (-pole - t • v) = f (-t) := by
    unfold f
    rw [neg_smul, show -pole - t • v = -(t • v) - pole by abel]
  simp only [weight, he]
  refine ((((hm.mul_const (radius (-pole - pole))).fun_mul hp).fun_pow 3).const_mul
    ((4 * Real.pi) ^ 3)).congr_deriv ?_
  simp only [neg_zero]
  ring

private theorem middle_diff (h : IsAdmissible K) (A B C : Tensor) :
    DifferentiableAt ℝ (fun u : Point 2 => K ![-pole, u, pole] ![A, B, C]) 0 := by
  have hd : DifferentiableAt ℝ (fun x => K x ![A, B, C]) ![-pole, 0, pole] :=
    ((h.smooth ![A, B, C]).differentiableOn (by simp)).differentiableAt
      ((isOpen_setOf_injective_config 2 3).mem_nhds pole_triple)
  have hu : DifferentiableAt ℝ (fun u : Point 2 => ![-pole, u, pole]) 0 := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact differentiableAt_const _
    · exact differentiableAt_id
    · exact differentiableAt_const _
  exact hd.comp 0 hu

/-- Along any line through the midpoint the derivative of the reduced
reading is the same weighted derivative of the original kernel. -/
theorem reduced_derivative (h : IsAdmissible K) (A B C : Tensor) (v : Point 2) :
    deriv (fun t : ℝ => reduced K (-pole) (t • v) pole A B C) 0 =
      weight (-pole) 0 pole *
        fderiv ℝ (fun u : Point 2 => K ![-pole, u, pole] ![A, B, C]) 0 v := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hd := (middle_diff h A B C).hasFDerivAt
  rw [← zero_smul ℝ v] at hd
  have he := (weight_midpoint v).fun_mul (hd.comp_hasDerivAt 0 hv)
  simpa only [reduced, Function.comp_def, zero_smul, zero_mul, zero_add] using he.deriv

/-- The divergence of the reduced kernel at the reference configuration. -/
theorem reduced_conservation (h : IsAdmissible K) (A C : Tensor) (b : Fin 3) :
    (∑ d : Fin 3, deriv (fun t : ℝ => reduced K (-pole) (t • (Pi.single d 1 : Point 2))
      pole A (Matrix.single d b 1) C) 0) = 0 := by
  have he := h.conserved _ pole_triple ![A, 0, C] 1 b
  simp only [update_middle, cons_val_one, cons_val_zero] at he
  simp only [reduced_derivative h, ← Finset.mul_sum, he, mul_zero]

end StressTensor.IsingIII.TTT
end
