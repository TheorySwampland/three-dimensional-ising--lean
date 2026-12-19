module

public import StressTensor.IsingIII.TTT.Wick.Spin.Frame

/-! Entrywise derivatives of spin matrices. Keeping the two matrix
orders distinct is essential for incoming and outgoing edges. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation Filter
open scoped Topology

variable {F G : ℝ → SpinMatrix} {P R : SpinMatrix}

/-- Two equal germs have the same entrywise slope. -/
theorem slope_unique (hF : Slope F P) (hG : Slope G R)
    (h : F =ᶠ[𝓝 0] G) : P = R := by
  refine Matrix.ext fun i j => (hF i j).unique ?_
  apply (hG i j).congr_of_eventuallyEq
  exact h.mono fun _ ht => congrArg (fun M : SpinMatrix => M i j) ht

theorem slope_const (A : SpinMatrix) : Slope (fun _ => A) 0 :=
  fun i j => hasDerivAt_const 0 (A i j)

theorem slope_smul (c : ℂ) (h : Slope F P) :
    Slope (fun t => c • F t) (c • P) :=
  fun i j => (h i j).const_mul c

/-- The two terms retain their original matrix order. -/
theorem slope_mul (hF : Slope F P) (hG : Slope G R) :
    Slope (fun t => F t * G t) (P * G 0 + F 0 * R) := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hF i k).fun_mul (hG k j)

theorem slope_mul_const (h : Slope F P) (B : SpinMatrix) :
    Slope (fun t => F t * B) (P * B) := by
  simpa only [Matrix.mul_zero, add_zero] using slope_mul h (slope_const B)

theorem slope_const_mul (A : SpinMatrix) (h : Slope F P) :
    Slope (fun t => A * F t) (A * P) := by
  simpa only [Matrix.zero_mul, zero_add] using slope_mul (slope_const A) h

theorem slope_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → SpinMatrix} {p : ι → SpinMatrix}
    (h : ∀ i, Slope (f i) (p i)) :
    Slope (fun t => ∑ i, f i t) (∑ i, p i) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun k _ => h k i j

end StressTensor.IsingIII.TTT.Wick.Spin
end
