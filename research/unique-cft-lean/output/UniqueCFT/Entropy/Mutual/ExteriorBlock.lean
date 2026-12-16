module

public import UniqueCFT.Entropy.MatrixTraceRestriction
public import UniqueCFT.Entropy.MatrixOverlap
import Mathlib.Tactic.Positivity

/-! A real operator-norm test on a bipartite system gives complex
contractions on the second factor by fixing the first pair of indices.
The bound is independent of both dimensions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Real row-column block on the second system. -/
def block (X : Matrix (A × B) (A × B) ℝ) (i j : A) : Matrix B B ℝ :=
  X.submatrix (fun a => (i, a)) (fun b => (j, b))

theorem block_square {X : Matrix (A × B) (A × B) ℝ} (h : ‖X‖ ≤ 1)
    (i j : A) (v : B → ℝ) :
    ∑ b, ((block X i j) *ᵥ v) b ^ 2 ≤ ∑ b, v b ^ 2 := by
  let w : A × B → ℝ := fun p => if p.1 = j then v p.2 else 0
  have hw : ∑ p, w p ^ 2 = ∑ b, v b ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [w, ite_pow]
  have hx (b : B) : ((block X i j) *ᵥ v) b = (X *ᵥ w) (i, b) := by
    simp [block, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w, mul_ite]
  have hn := sq_mulVec_le X w
  rw [hw] at hn
  have hs : ‖X‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  apply le_trans _ (hn.trans (mul_le_of_le_one_left (by positivity) hs))
  simp only [hx]
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun a => ∑ b, (X *ᵥ w) (a,b) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i)

/-- The contraction property is stated as a matrix inequality so that
it survives scalar extension from real to complex entries. -/
def Contractive (X : Matrix B B ℂ) : Prop := (1 - Xᴴ * X).PosSemidef

theorem block_contractive {X : Matrix (A × B) (A × B) ℝ} (h : ‖X‖ ≤ 1)
    (i j : A) : Contractive ((block X i j).map Complex.ofReal) := by
  let Y := block X i j
  have hy : (1 - Yᴴ * Y).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self _), fun v => ?_⟩
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_conjTranspose, star_star, sub_nonneg]
    simpa only [dotProduct, star_trivial, ← pow_two] using block_square h i j v
  unfold Contractive
  have he : 1 - (Y.map Complex.ofReal)ᴴ * (Y.map Complex.ofReal) =
      (1 - Yᴴ * Y).map Complex.ofReal := by
    ext a b
    by_cases hab : a = b <;> simp [Matrix.mul_apply, hab]
  rw [he]
  exact complexLift_posSemidef hy

end UniqueCFT.Entropy.Mutual.Remote
end
