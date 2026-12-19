module

public import StressTensor.IsingIII.Collision.Even.Derivative
import UniqueCFT.Analysis.Newton
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! Derivatives of the two factors in a null contraction of a radial power. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.EvenOrder

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {x : Point 2}

/-- The bilinear contraction with a real position. -/
def phase (z : Fin 3 → ℂ) (x : Point 2) : ℂ := ∑ i, z i * (x i : ℂ)

theorem phase_deriv (x : Point 2) (z : Fin 3 → ℂ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => phase z (x + t • Pi.single i 1)) (z i) 0 := by
  have h (t : ℝ) : phase z (x + t • Pi.single i 1) = phase z x + z i * (t : ℂ) := by
    simp [phase, Pi.single_apply, mul_ite, mul_add, apply_ite Complex.ofReal, Finset.sum_add_distrib]
  simp_rw [h]
  simpa only [Complex.ofReal_one, mul_one] using
    (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (z i)).const_add (phase z x))

theorem axis_deriv (x : Point 2) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => x + t • Pi.single i 1) (Pi.single i 1) 0 := by
  simpa only [one_smul] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : Point 2)).const_add x

theorem radial_smooth (hx : x ≠ 0) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun y => radius y ^ s) x := by
  simpa only [sub_zero] using (UniqueCFT.contDiffAt_radius_sub hx).rpow
    (contDiffAt_const (c := s)) (UniqueCFT.radius_sub_pos hx).ne'

theorem radial_deriv (hx : x ≠ 0) (s : ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => radius (x + t • Pi.single i 1) ^ s)
      (s * x i * radius x ^ (s - 2)) 0 := by
  have hr : 0 < radius x := by simpa only [sub_zero] using UniqueCFT.radius_sub_pos hx
  have hd : ContDiffAt ℝ ∞ radius (x + (0 : ℝ) • Pi.single i 1) := by
    simpa only [zero_smul, add_zero, sub_zero] using UniqueCFT.contDiffAt_radius_sub hx
  have he := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (axis_deriv x i)
  have hp : fderiv ℝ radius x (Pi.single i 1) = x i / radius x := by
    simpa only [sub_zero, Pi.zero_apply] using UniqueCFT.partial_radius_sub hx i
  simp only [zero_smul, add_zero, Function.comp_def, hp] at he
  refine (he.rpow_const (p := s) (Or.inl (by simpa using hr.ne'))).congr_deriv ?_
  rw [zero_smul, add_zero, Real.rpow_sub_one hr.ne', Real.rpow_sub hr, Real.rpow_two]
  ring

end StressTensor.IsingIII.Collision.EvenOrder
end
