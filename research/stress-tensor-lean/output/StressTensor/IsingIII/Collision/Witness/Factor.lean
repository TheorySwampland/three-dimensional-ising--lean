module

public import StressTensor.IsingIII.Collision.Witness.Jet
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! The vertical coordinate and the complex transverse phase are both
constant under the chosen null derivative. This persists at every order
of a jet along an affine slice. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Witness

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open EvenOrder
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative landing on the phase contracts to the null square.
The last coordinate does not vary in either contributing direction. -/
theorem phase_step {u : Point 2} (hu : u ≠ 0) {c : ℂ} {f g : Point 2 → ℂ}
    (hf : ∀ x, x ≠ 0 → f x = c * phase null x * ↑(x 2) * g x)
    (hg : ∀ i : Fin 3, DifferentiableAt ℝ (fun t : ℝ => g (u + t • Pi.single i 1)) 0) :
    (∑ i, null i * deriv (fun t : ℝ => f (u + t • Pi.single i 1)) 0) =
      c * phase null u * ↑(u 2) *
        ∑ i, null i * deriv (fun t : ℝ => g (u + t • Pi.single i 1)) 0 := by
  have hd (i : Fin 3) :
      null i * deriv (fun t : ℝ => f (u + t • Pi.single i 1)) 0 =
        (c * ↑(u 2) * g u) * (null i * null i) +
        (c * phase null u * ↑(u 2)) *
          (null i * deriv (fun t : ℝ => g (u + t • Pi.single i 1)) 0) := by
    by_cases hi : i = 2
    · simp [hi, null]
    have h := (((phase_deriv u null i).const_mul c).mul_const (u 2 : ℂ)).fun_mul
      (hg i).hasDerivAt
    have he := h.congr_of_eventuallyEq (f₁ := fun t : ℝ => f (u + t • Pi.single i 1)) (by
      filter_upwards [(axis_deriv u i).continuousAt.eventually_ne
        (show u + (0 : ℝ) • Pi.single i 1 ≠ 0 by simpa using hu)] with t ht
      have ht' : (u + t • Pi.single i 1 : Point 2) 2 = u 2 := by
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      rw [hf _ ht, ht'])
    rw [he.deriv]
    simp only [zero_smul, add_zero]
    ring
  simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum, null_sq, mul_zero, zero_add]

/-- On an affine slice, factoring a complex coordinate and the vertical
coordinate out of the initial contraction factors them out at every order. -/
theorem factor (Y : Point 2 → E) (b : Fin 3 → E)
    (hY : ∀ (u : Point 2) (t : ℝ) (i : Fin 3), Y (u + t • Pi.single i 1) = Y u + t • b i)
    (f : Fin 3 → E → ℝ) (g : Point 2 → ℝ) (c : ℂ)
    (hf : ∀ u, u ≠ 0 → ∀ i, ContDiffAt ℝ ∞ (f i) (Y u))
    (hg : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ g u)
    (he : ∀ u, u ≠ 0 → (∑ i, null i * ↑(f i (Y u))) = c * phase null u * ↑(u 2) * ↑(g u))
    (n : ℕ) {u : Point 2} (hu : u ≠ 0) :
    (∑ i, null i * jet n (f i) b null (Y u)) =
      c * phase null u * ↑(u 2) * jet n g (fun i => Pi.single i 1) null u := by
  induction n generalizing u with
  | zero => simpa only [jet_zero] using he u hu
  | succ n ih =>
    rw [sum_succ (hf u hu), jet_succ (hg u hu)]
    simp_rw [← hY]
    exact phase_step (f := fun x => ∑ i, null i * jet n (f i) b null (Y x)) hu
      (g := jet n g (fun i => Pi.single i 1) null) (fun _ hx => ih hx)
      (fun i => jet_line (hg u hu) n _ _ _)

end StressTensor.IsingIII.Collision.Witness
end
