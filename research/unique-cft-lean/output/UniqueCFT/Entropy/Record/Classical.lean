module

public import UniqueCFT.Entropy.Record.Test
public import UniqueCFT.Entropy.Mutual.Definition

/-!
# Transferring a classical variation estimate to a matrix test

The matrix attached to a classical label has trace one. Summing the
label's joint probability against these matrices gives the mixed state,
and replacing it by the product of the two classical marginals gives
the product of the matrix marginals. No positivity of the individual
label matrices is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {S I U : Type*} [Fintype S] [Fintype I] [Fintype U] [DecidableEq S]

def classicalMatrix (q : S → I → ℝ) (a b : I → U → ℝ) :
    Matrix (U × S) (U × S) ℝ :=
  ∑ s, ∑ i, q s i • registeredPair s (a i) (b i)

def independentTable (q : S → I → ℝ) (s : S) (i : I) : ℝ :=
  (∑ j, q s j) * ∑ t, q t i

def classicalError (q : S → I → ℝ) : ℝ :=
  ∑ s, ∑ i, |q s i - independentTable q s i|

theorem classicalMatrix_apply (q : S → I → ℝ) (a b : I → U → ℝ) (u v : U) (s t : S) :
    classicalMatrix q a b (u,s) (v,t) =
      if s = t then ∑ i, q s i * ((a i u * b i v) / (a i ⬝ᵥ b i)) else 0 := by
  simp only [classicalMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, registeredPair_apply]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · by_cases hs : s = t
    · simp [hs]
    · simp [hs, Ne.symm hs]
  · intro j _ hj
    simp [Ne.symm hj]

theorem traceLeft_classicalMatrix {q : S → I → ℝ} {a b : I → U → ℝ}
    (hd : ∀ i, 0 < a i ⬝ᵥ b i) (s t : S) :
    traceLeft (classicalMatrix q a b) s t = if s = t then ∑ i, q s i else 0 := by
  rw [traceLeft_apply]
  by_cases hs : s = t
  · simp only [classicalMatrix_apply, ite_eq_left hs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.mul_sum, ← Finset.sum_div]
      change q s i * ((a i ⬝ᵥ b i) / (a i ⬝ᵥ b i)) = q s i
      rw [div_self (hd i).ne', mul_one]
  · simp [classicalMatrix_apply, hs]

theorem product_classicalMatrix {q : S → I → ℝ} {a b : I → U → ℝ}
    (hd : ∀ i, 0 < a i ⬝ᵥ b i) :
    product (classicalMatrix q a b) = classicalMatrix (independentTable q) a b := by
  ext ⟨u,s⟩ ⟨v,t⟩
  rw [product, kronecker_apply, traceRight_apply, traceLeft_classicalMatrix hd,
    classicalMatrix_apply]
  by_cases hs : s = t
  · simp only [classicalMatrix_apply, ite_true, ite_eq_left hs]
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_mul, independentTable]
      ring
  · simp [hs]

theorem classicalMatrix_test [DecidableEq U] {q : S → I → ℝ} {a b : I → U → ℝ} {C : ℝ}
    (ha : ∀ i, ∑ u, a i u ^ 2 = 1) (hb : ∀ i, ∑ u, b i u ^ 2 = 1)
    (hd : ∀ i, 0 < a i ⬝ᵥ b i) (hc : ∀ i, 1 ≤ C * (a i ⬝ᵥ b i))
    (X : Matrix (U × S) (U × S) ℝ) :
    |((classicalMatrix q a b - product (classicalMatrix q a b)) * X).trace| ≤
      C * classicalError q * ‖X‖ := by
  rw [product_classicalMatrix hd]
  simp only [classicalMatrix, ← Finset.sum_sub_distrib, ← sub_smul, Matrix.sum_mul,
    Matrix.trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul]
  unfold classicalError
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (registeredPair_test s (ha i) (hb i) (hd i) (hc i) X)
    (abs_nonneg _)

end UniqueCFT.Entropy.Mutual
end
