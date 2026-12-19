module

public import StressTensor.IsingIII.Collision.Operator
public import StressTensor.IsingIII.Collision.Even.Power
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! Repeated null derivatives of a family of smooth real readings.
The contraction with the first null vector is kept inside subsequent
directional derivatives. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Witness

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open EvenOrder
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The jet of a smooth real reading is differentiable on every real line
through its evaluation point. -/
theorem jet_line {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (n : ℕ) (b : Fin 3 → E) (z : Fin 3 → ℂ) (v : E) :
    DifferentiableAt ℝ (fun t : ℝ => jet n f b z (x + t • v)) 0 := by
  have hd := (hf.of_le (show (↑(n + 1) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
    (Nat.cast_lt.mpr n.lt_succ_self)
  have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have he (I : Fin n → Fin 3) :
      DifferentiableAt ℝ (fun t : ℝ => (∏ i, z (I i)) *
        (iteratedFDeriv ℝ n f (x + t • v) (fun i => b (I i)) : ℂ)) 0 := by
    have h := (hd.continuousMultilinear_apply_const (fun i => b (I i))).hasFDerivAt
    rw [show x = x + (0 : ℝ) • v by simp] at h
    exact ((h.comp_hasDerivAt 0 hp).ofReal_comp.const_mul _).differentiableAt
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun I _ => (he I).hasDerivAt)).differentiableAt

/-- Move a single null contraction through a differentiated jet. -/
theorem sum_succ {f : Fin 3 → E → ℝ} {x : E} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x)
    (n : ℕ) (b : Fin 3 → E) :
    (∑ i, null i * jet (n + 1) (f i) b null x) =
      ∑ j, null j * deriv (fun t : ℝ =>
        ∑ i, null i * jet n (f i) b null (x + t • b j)) 0 := by
  have he (j : Fin 3) :
      deriv (fun t : ℝ => ∑ i, null i * jet n (f i) b null (x + t • b j)) 0 =
        ∑ i, null i * deriv (fun t : ℝ => jet n (f i) b null (x + t • b j)) 0 :=
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (jet_line (hf i) n b null (b j)).hasDerivAt.const_mul (null i))).deriv
  simp only [he, fun i => jet_succ (hf i) n b null, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end StressTensor.IsingIII.Collision.Witness
end
