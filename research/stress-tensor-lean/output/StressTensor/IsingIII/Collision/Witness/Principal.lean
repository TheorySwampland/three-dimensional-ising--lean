module

public import StressTensor.IsingIII.Collision.Witness.Factor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Recover the principal collision coefficient from the transverse
midpoint derivatives with both exterior points held fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Witness

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open EvenOrder
open scoped ContDiff Topology

/-- Varying the second block does not move the midpoint or either spectator. -/
theorem axis_line (u : Point 2) (t : ℝ) (i : Fin 3) :
    Function.update base 1 (u + t • Pi.single i 1) =
      Function.update base 1 u + t • axis 1 i := by
  funext j
  by_cases hj : j = 1
  · simp [hj, axis]
  · simp [axis, Function.update_of_ne hj, Pi.single_eq_of_ne hj]

/-- The two transverse derivatives determine every principal jet. Only
values with nonzero half-displacement enter the argument. -/
theorem principal_formula {f : Space → ℝ} {s c : ℝ}
    (hf : ∀ u : Point 2, u ≠ 0 → ContDiffAt ℝ ∞ f (Function.update base 1 u))
    (he : ∀ u : Point 2, u ≠ 0 → ∀ i : Fin 3, i ≠ 2 →
      fderiv ℝ f (Function.update base 1 u) (axis 0 i) = c * radius u ^ s * u 2 * u i)
    (n : ℕ) {u : Point 2} (hu : u ≠ 0) :
    principal n f (Function.update base 1 u) =
      (c : ℂ) * phase null u * ↑(u 2) *
        jet n (fun y => radius y ^ s) (fun i => Pi.single i 1) null u := by
  refine factor (Function.update base 1) (axis 1) axis_line
    (fun i y => fderiv ℝ f y (axis 0 i)) (fun y => radius y ^ s) c ?_
    (fun _ hy => radial_smooth hy s) ?_ n hu
  · intro y hy i
    exact ((hf y hy).fderiv_right (by simp)).clm_apply contDiffAt_const
  intro y hy
  simp only [Fin.sum_univ_three, phase, he y hy 0 (by decide), he y hy 1 (by decide)]
  simp [null]
  ring

/-- At the chosen displacement, both the transverse phase and the vertical
component equal one. -/
theorem principal_base {f : Space → ℝ} {s c : ℝ}
    (hf : ∀ u : Point 2, u ≠ 0 → ContDiffAt ℝ ∞ f (Function.update base 1 u))
    (he : ∀ u : Point 2, u ≠ 0 → ∀ i : Fin 3, i ≠ 2 →
      fderiv ℝ f (Function.update base 1 u) (axis 0 i) = c * radius u ^ s * u 2 * u i)
    (n : ℕ) :
    principal n f base =
      (c : ℂ) * jet n (fun y => radius y ^ s) (fun i => Pi.single i 1) null (base 1) := by
  have h := principal_formula hf he n base_mem.1
  rw [Function.update_eq_self, show phase null (base 1) = 1 by
    simp [phase, null, base, Fin.sum_univ_three], show base 1 2 = 1 by rfl,
    Complex.ofReal_one, mul_one, mul_one] at h
  exact h

end StressTensor.IsingIII.Collision.Witness
end
