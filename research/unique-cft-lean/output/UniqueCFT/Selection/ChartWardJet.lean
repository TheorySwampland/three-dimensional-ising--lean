module

public import UniqueCFT.Selection.ChartWard

/-! Finite-order reciprocity. A polynomial in the infinitesimal generator
is symmetric in the same pairing. The two coordinate maps of a compressed
step may be different, as happens for the inclusion and the graph derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open scoped Matrix

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {D H B C E F : Matrix ι ι R}

/-- This includes a truncated exponential at a nilpotent generator.
Neither division in the coefficient ring nor invertibility is needed. -/
theorem polynomial_symmetry (h : H * D = Dᵀ * H) (s : Finset ℕ) (a : ℕ → R) :
    H * (∑ n ∈ s, a n • D ^ n) = (∑ n ∈ s, a n • D ^ n)ᵀ * H := by
  rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [Matrix.transpose_smul, Matrix.transpose_pow, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (a n • ·) (SemiconjBy.pow_right h n)

/-- A matrix identity for the two readings of a single step. The
difference between them is absorbed into the left multiplier. -/
theorem compressed_symmetry (hH : H.IsSymm) (hB : H * B = Bᵀ * H)
    (hF : (B - 1) * C = E * F) : ((Cᵀ * H * E) * F).IsSymm := by
  have hs : (H * (B - 1)).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, hH.eq, Matrix.transpose_sub, Matrix.transpose_one, sub_mul,
      mul_sub, hB, mul_one, one_mul]
  rw [Matrix.mul_assoc, ← hF, ← Matrix.mul_assoc, Matrix.mul_assoc Cᵀ H]
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs.eq]
  simp only [Matrix.mul_assoc]

variable [Fintype κ] [DecidableEq κ]

/-- A readout intertwining the full derivative and the finite step
restricts to the required relation along the reduced graph. -/
theorem graph_relation {A : Matrix κ κ R} {J i : Matrix κ ι R} {L : Matrix ι κ R}
    (hA : L * A = B * L) (hJ : (A - 1) * J = i * F) :
    (B - 1) * (L * J) = (L * i) * F := by
  rw [Matrix.mul_assoc L i, ← hJ, ← Matrix.mul_assoc L, Matrix.mul_sub, hA,
    Matrix.mul_one, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]

/-- The two-window identity supplies compressed symmetry directly over
any commutative coefficient ring, in particular over a finite jet ring. -/
theorem jet_symmetry (K : (Pair → ℝ) →+ Matrix ι ι R) {χ ψ : Point → ℝ}
    (hχ : Differentiable ℝ χ) (hψ : Differentiable ℝ ψ)
    (hs : K (weight (window χ ψ) ∘ Prod.swap) = (K (weight (window χ ψ)))ᵀ)
    (hw : ∑ v ∈ ten, residual K D v (coefficient v * window χ ψ) = 0)
    (s : Finset ℕ) (a : ℕ → R) (hB : B = ∑ n ∈ s, a n • D ^ n)
    {A : Matrix κ κ R} {J i : Matrix κ ι R} {L : Matrix ι κ R}
    (hA : L * A = B * L) (hJ : (A - 1) * J = i * F) :
    (((L * J)ᵀ * K (weight (window χ ψ)) * (L * i)) * F).IsSymm := by
  refine compressed_symmetry (pair_symmetric K χ ψ hs) ?_ (graph_relation hA hJ)
  rw [hB]
  exact polynomial_symmetry (generator_symmetry K D hχ hψ hw) s a

end UniqueCFT.Selection.ChartWard
end
