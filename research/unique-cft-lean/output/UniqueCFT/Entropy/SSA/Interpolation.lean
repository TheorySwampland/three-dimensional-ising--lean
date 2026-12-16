module

public import UniqueCFT.Entropy.SSA.Variation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Interpolation from the entropy of a joint state to that of its marginal.

The derivative at an interior time is expressed through the quadratic
maximum. Comparing derivatives before and after a second partial trace
proves the desired endpoint comparison. No nonsingularity is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.SSA

open Matrix
open scoped Kronecker
open Set

namespace Resolution

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] {A S : Matrix ι ι ℝ}

def path (D : Resolution A) (E : Resolution S) (t : ℝ) :=
  ∑ i, ∑ j, D.weight E i j * Real.log (blend (D.val j) (E.val i) t)

theorem path_zero (D : Resolution A) (E : Resolution S) :
    D.path E 0 = ∑ j, D.val j * Real.log (D.val j) := by
  simp only [path, blend, sub_zero, one_mul, zero_mul, add_zero]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, D.sum_column]

theorem sum_weight (D : Resolution A) (E : Resolution S) :
    ∑ i, ∑ j, D.weight E i j = A.trace := by
  rw [Finset.sum_comm]
  simp_rw [D.sum_column]
  simpa only [Matrix.mul_one, D.left, Matrix.one_apply_eq, mul_one] using (D.trace_mul 1).symm

theorem path_derivative (D : Resolution A) (E : Resolution S)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (D.path E) ((A.trace - D.maximum E t) / t) t := by
  have h : HasDerivAt (D.path E)
      (∑ i, ∑ j, (D.weight E i j - peak (D.val j) (E.val i) (D.overlap E i j) t) / t) t := by
    unfold path
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      log_term_derivative (D.nonneg j) (E.nonneg i) ht (D.overlap E i j)
  simpa only [← Finset.sum_div, Finset.sum_sub_distrib, D.sum_weight E, maximum] using h

variable [Fintype κ] [DecidableEq κ]

theorem path_continuous {B : Matrix (ι × κ) (ι × κ) ℝ}
    (D : Resolution B) (E : Resolution (traceLeft B)) :
    ContinuousOn (D.path (E.lift ι)) (Icc 0 1) := by
  unfold path
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    log_term_continuous (D.nonneg j) (D.overlap (E.lift ι) i j) (D.weight_le E i j)

theorem path_one {B : Matrix (ι × κ) (ι × κ) ℝ}
    (D : Resolution B) (E : Resolution (traceLeft B)) :
    D.path (E.lift ι) 1 = ∑ k, E.val k * Real.log (E.val k) := by
  simp only [path, blend, sub_self, zero_mul, one_mul, zero_add]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ a, ∑ j : ι × κ, D.weight (E.lift ι) (a, k) j * Real.log (E.val k)) = _
  simp_rw [← Finset.sum_mul, D.sum_group E]

variable [Fintype τ] [DecidableEq τ]

theorem path_monotone {B : Matrix (ι × κ × τ) (ι × κ × τ) ℝ}
    (D : Resolution B) (E : Resolution (traceLeft B))
    (D' : Resolution (reduce B)) (E' : Resolution (traceLeft (reduce B))) :
    MonotoneOn (D'.path (E'.lift ι) - D.path (E.lift ι)) (Icc 0 1) := by
  have he : reduce ((1 : Matrix ι ι ℝ) ⊗ₖ traceLeft B) =
      (1 : Matrix ι ι ℝ) ⊗ₖ traceLeft (reduce B) := by
    rw [reduce_one_kronecker, traceLeft_reduce]
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    ((D'.path_continuous E').sub (D.path_continuous E))
    (f' := fun t => ((reduce B).trace - D'.maximum (E'.lift ι) t) / t -
      (B.trace - D.maximum (E.lift ι) t) / t)
  · rw [interior_Icc]
    exact fun _ ht => ((D'.path_derivative _ ht).sub (D.path_derivative _ ht)).hasDerivWithinAt
  rw [interior_Icc]
  intro t ht
  rw [trace_reduce]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right
    (sub_le_sub_left (D.maximum_reduce (E.lift ι) D' (E'.lift ι) he ht) _) ht.1.le)

end Resolution

end UniqueCFT.Entropy.SSA
end
