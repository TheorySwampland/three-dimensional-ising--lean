module

public import UniqueCFT.Entropy.Kosaki.FiberExterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exterior generators in counting coordinates.

A retained label partitions the exterior alphabet. On each part the
update projects onto the reference square root, normalized on that
part. This vector depends only on the exterior record, so the operator
commutes exactly with every matrix on the interior coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Update

variable {W D : Type*} [Fintype W] [DecidableEq W] [DecidableEq D]
    (label : W → D) (g : W → ℝ)

/-- Reference mass of a retained label. Only realized labels are used. -/
def mass (d : D) : ℝ := ∑ z, if label z = d then g z ^ 2 else 0

omit [DecidableEq W] in
theorem mass_pos (hg : ∀ z, g z ≠ 0) (w : W) : 0 < mass label g (label w) := by
  unfold mass
  refine Finset.sum_pos' (fun z _ => ?_) ⟨w, Finset.mem_univ _, ?_⟩
  · split
    · exact sq_nonneg _
    · exact le_rfl
  · simp only [↓reduceIte]
    exact sq_pos_of_ne_zero (hg _)

/-- The rank-one update in each retained sector. -/
def projection : Matrix W W ℝ := .of fun w z =>
  if label z = label w then g w * g z / mass label g (label w) else 0

omit [DecidableEq W] in
theorem transpose : (projection label g)ᵀ = projection label g := by
  ext w z
  by_cases h : label z = label w
  · simp [projection, h, mul_comm]
  · simp [projection, h, Ne.symm h]

omit [DecidableEq W] in
theorem idempotent : projection label g * projection label g = projection label g := by
  ext w z
  rw [Matrix.mul_apply]
  by_cases h : label z = label w
  · let m := mass label g (label w)
    calc
      _ = ∑ t, (g w * g z / m ^ 2) * (if label t = label w then g t ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : label t = label w
        · simp only [projection, Matrix.of_apply, h, ht, ite_true, m]
          ring
        · simp [projection, h, ht]
      _ = (g w * g z / m ^ 2) * m := (Finset.mul_sum _ _ _).symm
      _ = g w * g z / m := by
        by_cases hm : m = 0
        · simp [hm]
        · field_simp
      _ = _ := by simp [projection, h, m]
  · simp only [projection, Matrix.of_apply, h, ite_false]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : label t = label w <;> simp [ht, h]

theorem norm_le : ‖projection label g‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self (projection label g)
  rw [conjTranspose_eq_transpose_of_trivial, transpose, idempotent] at he
  nlinarith only [he, sq_nonneg (‖projection label g‖ - 1)]

theorem diagonal_norm_le {f : W → ℝ} (hf : ∀ w, |f w| ≤ 1) :
    ‖diagonal f‖ ≤ 1 := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w => (Real.norm_eq_abs _).trans_le (hf w)

end Update

end UniqueCFT.StripWindow
end
