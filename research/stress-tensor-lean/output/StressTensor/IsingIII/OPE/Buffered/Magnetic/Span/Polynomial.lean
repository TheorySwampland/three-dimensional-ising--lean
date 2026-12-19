module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Complex.Basic

/-! Along an affine line each multilinear term is a finite sum of
scalar powers indexed by subsets of its argument slots. This requires
neither symmetry of the coefficients nor convergence of the series. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line_term (P : FormalMultilinearSeries ℝ E ℂ) (k : ℕ) (x h : E) (t : ℝ) :
    P k (fun _ => x + t • h) =
      ∑ s : Finset (Fin k), t ^ s.card • P k (s.piecewise (fun _ => h) (fun _ => x)) := by
  rw [add_comm x]
  change P k ((fun _ => t • h) + fun _ => x) = _
  rw [(P k).map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  let v := s.piecewise (fun _ => h) (fun _ => x)
  have he : s.piecewise (fun i => t • v i) v = s.piecewise (fun _ => t • h) (fun _ => x) := by
    funext i
    by_cases hi : i ∈ s <;> simp [v, Finset.piecewise, hi]
  simpa only [he, Finset.prod_const] using (P k).map_piecewise_smul (fun _ => t) v s

/-- The term of arity k has degree at most k on every affine line,
so an n-fold difference kills the entire partial sum through k < n. -/
theorem partialSum_diff_zero (P : FormalMultilinearSeries ℝ E ℂ) (n : ℕ) (x h : E) :
    (fwdDiff h)^[n] (P.partialSum n) x = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [FormalMultilinearSeries.partialSum, ← Nat.cast_smul_eq_nsmul ℝ,
    line_term, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hs : s.card < n :=
    (s.card_le_univ.trans_eq (Fintype.card_fin k)).trans_lt (Finset.mem_range.mp hk)
  have hz := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hs) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at hz
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at hz
  simp only [← smul_assoc, ← Finset.sum_smul, hz, zero_smul]

end StressTensor.IsingIII.OPE.Buffered.Magnetic
