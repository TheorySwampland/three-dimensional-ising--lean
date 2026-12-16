module

public import UniqueCFT.Entropy.SSA.Spectrum

/-! Tensor eigenbases and the marginals of the spectral weights.

Conjugation by independent orthogonal matrices commutes with partial trace
over either factor. Consequently summing a spectral weight over the other
output index gives the weight of a marginal, summed over its input basis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.SSA.Resolution

open Matrix
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : Matrix (ι × κ) (ι × κ) ℝ} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

/-- Tensor eigenbasis, with eigenvalues indexed by pairs. -/
def tensor (E : Resolution A) (F : Resolution B) : Resolution (A ⊗ₖ B) where
  U := E.U ⊗ₖ F.U
  val i := E.val i.1 * F.val i.2
  nonneg i := mul_nonneg (E.nonneg i.1) (F.nonneg i.2)
  left := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, E.left, F.left, one_kronecker_one]
  right := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, E.right, F.right, one_kronecker_one]
  factor := by
    rw [← diagonal_kronecker_diagonal, ← kroneckerMap_transpose, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← E.factor, ← F.factor]

omit [DecidableEq ι] in
private theorem trace_turn (U M X : Matrix ι ι ℝ) :
    (Uᵀ * M * U * X).trace = (M * (U * X * Uᵀ)).trace := by
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem trace_right_tensor (E : Resolution A) (F : Resolution B)
    (ρ : Matrix (ι × κ) (ι × κ) ℝ) :
    traceRight ((E.U ⊗ₖ F.U)ᵀ * ρ * (E.U ⊗ₖ F.U)) = E.Uᵀ * traceRight ρ * E.U := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [← trace_mul_kronecker_one, trace_turn, trace_turn, ← kroneckerMap_transpose,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, F.right,
    trace_mul_kronecker_one]

private theorem trace_left_tensor (E : Resolution A) (F : Resolution B)
    (ρ : Matrix (ι × κ) (ι × κ) ℝ) :
    traceLeft ((E.U ⊗ₖ F.U)ᵀ * ρ * (E.U ⊗ₖ F.U)) = F.Uᵀ * traceLeft ρ * F.U := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [← traceLeft_mul_one_kronecker, trace_traceLeft, trace_turn, trace_turn,
    ← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, E.right, ← trace_traceLeft, traceLeft_mul_one_kronecker]

theorem sum_weight_right (D : Resolution ρ) (D₁ : Resolution (traceRight ρ))
    (E : Resolution A) (F : Resolution B) (i : ι) :
    ∑ k : κ, ∑ j, D.weight (E.tensor F) (i, k) j = ∑ l, D₁.weight E i l := by
  simp_rw [sum_row]
  rw [← traceRight_apply]
  exact congrArg (fun M => M i i) (trace_right_tensor E F ρ)

theorem sum_weight_left (D : Resolution ρ) (D₂ : Resolution (traceLeft ρ))
    (E : Resolution A) (F : Resolution B) (k : κ) :
    ∑ i : ι, ∑ j, D.weight (E.tensor F) (i, k) j = ∑ l, D₂.weight F k l := by
  simp_rw [sum_row]
  rw [← traceLeft_apply]
  exact congrArg (fun M => M k k) (trace_left_tensor E F ρ)

theorem product_support (D : Resolution ρ) (E : Resolution (traceRight ρ))
    (F : Resolution (traceLeft ρ)) (x j : ι × κ) (hw : D.weight (E.tensor F) x j ≠ 0) :
    0 < (E.tensor F).val x := by
  obtain ⟨i, k⟩ := x
  have h : 0 < ∑ l, D.weight (E.tensor F) (i, k) l :=
    lt_of_lt_of_le ((D.weight_nonneg _ _ _).lt_of_ne hw.symm)
      (Finset.single_le_sum (fun l _ => D.weight_nonneg _ _ l) (Finset.mem_univ j))
  apply mul_pos
  · have he := lt_of_lt_of_le h (Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun l _ => D.weight_nonneg (E.tensor F) (i, a) l)
      (Finset.mem_univ k))
    rwa [D.sum_weight_right E, E.sum_row, E.diagonalize, diagonal_apply_eq] at he
  · have hf := lt_of_lt_of_le h (Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun l _ => D.weight_nonneg (E.tensor F) (a, k) l)
      (Finset.mem_univ i))
    rwa [D.sum_weight_left F, F.sum_row, F.diagonalize, diagonal_apply_eq] at hf

theorem support_right (D : Resolution ρ) (D₁ : Resolution (traceRight ρ))
    (E : Resolution A) (F : Resolution B)
    (hs : ∀ i j, D.weight (E.tensor F) i j ≠ 0 → 0 < (E.tensor F).val i)
    (i j : ι) (hw : D₁.weight E i j ≠ 0) : 0 < E.val i := by
  have h : 0 < ∑ l, D₁.weight E i l :=
    lt_of_lt_of_le ((D₁.weight_nonneg _ _ _).lt_of_ne hw.symm)
      (Finset.single_le_sum (fun l _ => D₁.weight_nonneg _ _ l) (Finset.mem_univ j))
  rw [← D.sum_weight_right D₁ E F] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact pos_of_mul_pos_left (hs (i, k) l hl) (F.nonneg k)

theorem support_left (D : Resolution ρ) (D₂ : Resolution (traceLeft ρ))
    (E : Resolution A) (F : Resolution B)
    (hs : ∀ i j, D.weight (E.tensor F) i j ≠ 0 → 0 < (E.tensor F).val i)
    (i j : κ) (hw : D₂.weight F i j ≠ 0) : 0 < F.val i := by
  have h : 0 < ∑ l, D₂.weight F i l :=
    lt_of_lt_of_le ((D₂.weight_nonneg _ _ _).lt_of_ne hw.symm)
      (Finset.single_le_sum (fun l _ => D₂.weight_nonneg _ _ l) (Finset.mem_univ j))
  rw [← D.sum_weight_left D₂ E F] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact pos_of_mul_pos_right (hs (k, i) l hl) (E.nonneg k)

end UniqueCFT.Entropy.SSA.Resolution
end
