module

public import StressTensor.IsingIII.Collision.Profile.Axis
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The two exterior points lie on the third axis. At this configuration
only the transverse factor contributes to the midpoint derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Profile

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Topology

variable {u : Point 2} {Δ C : ℝ}

theorem transverse_deriv (hu : u ≠ 0) (i : Fin 3) (hi : i ≠ 2) :
    fderiv ℝ transverse (axial u) (axis 0 i) = -(3 / 4 : ℝ) * u i := by
  have hv (j : Fin 3) : DifferentiableAt ℝ (fun x => vector x j) (axial u) :=
    (contDiffAt_pi.mp (vector_smooth (axial_mem hu)) j).differentiableAt (by simp)
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun x : Space => x 1 j) (axial u) := by fun_prop
  unfold transverse
  rw [fderiv_fun_add ((hd 0).fun_mul (hv 0)) ((hd 1).fun_mul (hv 1)),
    fderiv_fun_mul (hd 0) (hv 0), fderiv_fun_mul (hd 1) (hv 1)]
  simp only [add_apply, smul_apply, smul_eq_mul, vector_axial,
    vector_deriv u i 0 (by decide), vector_deriv u i 1 (by decide)]
  fin_cases i
  case «2» => exact (hi rfl).elim
  all_goals simp [axial, mul_comm]

/-- Midpoint differentiation in either transverse direction at the axial
configuration. The normalization has a definite sign for positive C. -/
theorem center_formula (Δ C : ℝ) (hu : u ≠ 0) (i : Fin 3) (hi : i ≠ 2) :
    fderiv ℝ (profile Δ C) (axial u) (axis 0 i) =
      -(27 * Δ ^ 2 / (256 * Real.pi ^ 2 * C)) * radius u ^ (1 - 2 * Δ) * u 2 * u i := by
  have hx := axial_mem hu
  rw [profile_eq, fderiv_fun_mul ((amplitude_smooth Δ C hx).differentiableAt (by simp))
    ((transverse_smooth hx).differentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul, transverse_axial, amplitude_axial,
    transverse_deriv hu i hi, zero_mul, add_zero, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The transverse derivative has one and the same nonzero coefficient
for all nonzero half-displacements and both transverse directions. -/
theorem center (hΔ : 0 < Δ) (hC : 0 < C) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ u : Point 2, u ≠ 0 → ∀ i : Fin 3, i ≠ 2 →
      fderiv ℝ (profile Δ C) (Function.update base 1 u) (axis 0 i) =
        c * radius u ^ (1 - 2 * Δ) * u 2 * u i := by
  exact ⟨-(27 * Δ ^ 2 / (256 * Real.pi ^ 2 * C)), neg_ne_zero.mpr (by positivity),
    fun _ hu i hi => center_formula Δ C hu i hi⟩

end StressTensor.IsingIII.Collision.Profile
end
