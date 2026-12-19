module

public import StressTensor.IsingIII.Collision.Profile.Smooth
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The two exterior points lie on the third axis. At this configuration
the transverse derivative of the inverted separation is independent
of the half-displacement. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Profile

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Topology
open UniqueCFT (radius_pos_of_ne)

variable {u : Point 2} {Δ C : ℝ}

/-- Change only the half-displacement, retaining the two axial points. -/
def axial (u : Point 2) : Space := Function.update base 1 u

theorem axial_mem (hu : u ≠ 0) : axial u ∈ region := by
  simpa [region, axial, Function.update] using
    (show u ≠ 0 ∧ base 0 ≠ base 2 ∧ base 0 ≠ base 3 ∧ base 2 ≠ base 3 from ⟨hu, base_mem.2⟩)

theorem vector_axial (u : Point 2) : vector (axial u) = ![0, 0, 1 / 2] := by
  funext i
  fin_cases i <;>
    norm_num [vector, axial, Function.update, base, UniqueCFT.Kelvin.inv,
      UniqueCFT.radius_sq_eq_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem transverse_axial (u : Point 2) : transverse (axial u) = 0 := by
  simp [transverse, vector_axial]

theorem amplitude_axial (Δ C : ℝ) (u : Point 2) :
    amplitude Δ C (axial u) =
      (-(3 * Δ) / (8 * Real.pi * C)) * (-(3 * Δ) / (8 * Real.pi)) *
        radius u ^ (1 - 2 * Δ) * u 2 := by
  rw [amplitude, vector_axial, UniqueCFT.radius_sq_eq_dotProduct]
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [axial, Function.update, base, radius, dotProduct, Fin.sum_univ_succ, hs]
  ring

theorem coordinate_deriv (x v : Space) (k : Fin 4) (j : Fin 3) :
    fderiv ℝ (fun y : Space => y k j) x v = v k j := by
  exact DFunLike.congr_fun
    (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) j (x k)).comp x
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => Point 2) k x)).fderiv) v

/-- For a transverse component of the separation, each derivative of a
radial weight is multiplied by a vanishing coordinate. -/
theorem vector_deriv (u : Point 2) (i j : Fin 3) (hj : j ≠ 2) :
    fderiv ℝ (fun y => vector y j) (axial u) (axis 0 i) =
      -(3 / 4 : ℝ) * (Pi.single i 1 : Point 2) j := by
  let w (k : Fin 4) (x : Space) := (radius (x k - x 0) ^ 2)⁻¹
  have hw (k : Fin 4) (h : axial u k ≠ axial u 0) :
      DifferentiableAt ℝ (w k) (axial u) := by
    have hs : ContDiffAt ℝ ∞ (fun x : Space => x k - x 0) (axial u) := by fun_prop
    have hr := (radius_smooth (sub_ne_zero.mpr h)).comp (axial u) hs
    have hi := (hr.pow 2).inv (pow_ne_zero _ (radius_pos_of_ne _ (sub_ne_zero.mpr h)).ne')
    exact hi.differentiableAt (by simp)
  have h₂ := hw 2 (by simpa [axial, Function.update] using base_mem.2.1.symm)
  have h₃ := hw 3 (by simpa [axial, Function.update] using base_mem.2.2.1.symm)
  have hd (k : Fin 4) : DifferentiableAt ℝ (fun x : Space => x k j) (axial u) := by fun_prop
  change fderiv ℝ (fun y => w 2 y * (y 2 j - y 0 j) - w 3 y * (y 3 j - y 0 j))
    (axial u) (axis 0 i) = _
  rw [fderiv_fun_sub (h₂.fun_mul ((hd 2).fun_sub (hd 0))) (h₃.fun_mul ((hd 3).fun_sub (hd 0))),
    fderiv_fun_mul h₂ ((hd 2).fun_sub (hd 0)), fderiv_fun_mul h₃ ((hd 3).fun_sub (hd 0)),
    fderiv_fun_sub (hd 2) (hd 0), fderiv_fun_sub (hd 3) (hd 0)]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, coordinate_deriv]
  fin_cases j
  case «2» => exact (hj rfl).elim
  all_goals
    norm_num [w, axial, Function.update, base, axis, UniqueCFT.radius_sq_eq_dotProduct,
      dotProduct, Fin.sum_univ_succ, Pi.single_apply]
    split <;> norm_num

end StressTensor.IsingIII.Collision.Profile
end
