module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span.Tail
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span.Difference
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span.Extrapolate
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a point of joint analyticity of the Gram kernel, every short
grid contained in a single fixed ball admits geometric extrapolation. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A grid whose first half takes values in M has its endpoint within
C 2⁻ⁿ of M. The same ball and constant work for all orders and steps. -/
theorem analytic_grid (v : X → H) {p : X}
    (hk : AnalyticAt ℝ (fun z : X × X => ⟪v z.1,v z.2⟫_ℂ) (p,p)) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (M : Submodule ℂ H) (x h : X) (n : ℕ),
      (∀ k : ℕ, k ≤ 2*n → ‖x + k • h‖ ≤ r) →
      (∀ k : ℕ, k ≤ n → v (p + (x + k • h)) ∈ M) →
      ∃ w ∈ M, ‖v (p + (x + (2*n) • h)) - w‖ ≤ C * (1/2 : ℝ) ^ n := by
  obtain ⟨C,hC,r,hr,P,hP⟩ := analytic_tail hk
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, r, hr, ?_⟩
  intro M x h n hx hM
  let u := fun a => v (p + a)
  have hd (j : ℕ) (hj : j ≤ n) :
      ‖(fwdDiff h)^[n] u (x + j • h)‖ ≤ Real.sqrt C * (1/8 : ℝ) ^ n := by
    refine diff_bound u _ h n hC.le (P.partialSum n)
      (fun z => partialSum_diff_zero P n z _) ?_
    intro i hi k hk
    have hs (l : ℕ) (hl : l ≤ n) : ‖x + j • h + l • h‖ ≤ r := by
      rw [add_assoc, ← add_nsmul]
      exact hx (j+l) (by omega)
    apply hP n (x + j • h + i • h, x + j • h + k • h)
    exact max_le (hs i hi) (hs k hk)
  obtain ⟨w,hw,hb⟩ := extrapolate u M x h n (by positivity) hM hd
  refine ⟨w,hw,hb.trans_eq ?_⟩
  rw [pow_mul, mul_left_comm, ← mul_pow]
  norm_num

end StressTensor.IsingIII.OPE.Buffered.Magnetic
