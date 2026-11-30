module

public import NonzeroQFT.InsertionAnalyticDerivative
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith

/-! Conservation of the norm of the imaginary-time exponential of a symmetric iteration. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem insertionAnalyticVector_inner_shift (v : ℕ → H)
    (hv : ∀ i j, inner ℂ (v (i + 1)) (v j) = inner ℂ (v i) (v (j + 1)))
    (hs : ∀ m (z : ℂ), Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • v (n + m)‖))
    (m k : ℕ) (z w : ℂ) :
    inner ℂ (insertionAnalyticVector v (m + 1) z) (insertionAnalyticVector v k w) =
      inner ℂ (insertionAnalyticVector v m z) (insertionAnalyticVector v (k + 1) w) := by
  let a (n : ℕ) := z ^ n / (n.factorial : ℂ)
  let b (n : ℕ) := w ^ n / (n.factorial : ℂ)
  change (innerSLFlip ℂ (insertionAnalyticVector v k w))
      (∑' n : ℕ, a n • v (n + (m + 1))) =
    (innerSLFlip ℂ (insertionAnalyticVector v (k + 1) w))
      (∑' n : ℕ, a n • v (n + m))
  rw [ContinuousLinearMap.map_tsum _ (hs (m + 1) z).of_norm,
    ContinuousLinearMap.map_tsum _ (hs m z).of_norm]
  apply tsum_congr
  intro i
  change (innerSL ℂ (a i • v (i + (m + 1)))) (∑' n : ℕ, b n • v (n + k)) =
    (innerSL ℂ (a i • v (i + m))) (∑' n : ℕ, b n • v (n + (k + 1)))
  rw [ContinuousLinearMap.map_tsum _ (hs k w).of_norm,
    ContinuousLinearMap.map_tsum _ (hs (k + 1) w).of_norm]
  apply tsum_congr
  intro j
  simp only [innerSL_apply_apply, inner_smul_left, inner_smul_right, ← Nat.add_assoc, hv]

/-- A symmetric iteration with an entire exponential series preserves its norm along the
imaginary axis. -/
theorem insertionAnalyticVector_norm_imag (v : ℕ → H)
    (hv : ∀ i j, inner ℂ (v (i + 1)) (v j) = inner ℂ (v i) (v (j + 1)))
    (hs : ∀ m (z : ℂ), Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • v (n + m)‖))
    (t : ℝ) :
    ‖insertionAnalyticVector v 0 ((t : ℂ) * Complex.I)‖ = ‖v 0‖ := by
  let f (s : ℝ) := insertionAnalyticVector v 0 ((s : ℂ) * Complex.I)
  let g (s : ℝ) := inner ℂ (f s) (f s)
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    let z : ℂ := (s : ℂ) * Complex.I
    have hline : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I s := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    have hf : HasDerivAt f (Complex.I • insertionAnalyticVector v 1 z) s := by
      simpa only [f, Function.comp_def] using
        (insertionAnalyticVector_hasDerivAt v 0 (hs 0) z).scomp s hline
    have hshift : inner ℂ (insertionAnalyticVector v 1 z) (f s) =
        inner ℂ (f s) (insertionAnalyticVector v 1 z) :=
      insertionAnalyticVector_inner_shift v hv hs 0 0 z z
    convert hf.inner ℂ hf using 1
    rw [inner_smul_right, inner_smul_left, hshift, Complex.conj_I, neg_mul, add_neg_cancel]
  have heq : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have hsq : ‖f t‖ ^ 2 = ‖f 0‖ ^ 2 := by
    have hre := congrArg Complex.re heq
    change RCLike.re (inner ℂ (f t) (f t)) = RCLike.re (inner ℂ (f 0) (f 0)) at hre
    simpa only [inner_self_eq_norm_sq] using hre
  have hnorm : ‖f t‖ = ‖f 0‖ := by
    nlinarith [norm_nonneg (f t), norm_nonneg (f 0)]
  simpa [f, insertionAnalyticVector_zero] using hnorm

end NonzeroQFT
