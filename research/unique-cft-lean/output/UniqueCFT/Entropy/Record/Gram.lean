module

public import UniqueCFT.Entropy.Mutual.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A weighted rank-one inequality

The comparison is in the positive-semidefinite order. Only a scalar
Cauchy–Schwarz estimate is used in testing its quadratic form.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder

variable {I U V : Type*}

def outer (a : U → ℝ) : Matrix U U ℝ := vecMulVec a a

theorem outer_posSemidef (a : U → ℝ) : (outer a).PosSemidef := by
  simpa only [outer, star_trivial] using Matrix.posSemidef_vecMulVec_self_star a

theorem outer_trace [Fintype U] (a : U → ℝ) :
    (outer a).trace = ∑ i, a i ^ 2 := by
  simp only [outer, trace_vecMulVec, dotProduct, sq]

theorem outer_tensor (a : U → ℝ) (b : V → ℝ) :
    outer (fun p : U × V => a p.1 * b p.2) = outer a ⊗ₖ outer b := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [kronecker_apply]
  simp only [outer, vecMulVec_apply]
  ring

theorem outer_eval [Fintype U] (a x : U → ℝ) :
    x ⬝ᵥ (outer a *ᵥ x) = (x ⬝ᵥ a) ^ 2 := by
  have he : outer a *ᵥ x = (a ⬝ᵥ x) • a := by
    funext i
    simp only [mulVec, dotProduct, outer, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, dotProduct_smul, smul_eq_mul, dotProduct_comm a, sq]

variable [Fintype I]

theorem sum_outer_posSemidef (a : I → U → ℝ) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i • outer (a i)).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ =>
    ((outer_posSemidef _).smul (hp i)).nonneg)

theorem sum_outer_trace [Fintype U] {a : I → U → ℝ} {p : I → ℝ}
    (hp : ∑ i, p i = 1) (ha : ∀ i, ∑ u, a i u ^ 2 = 1) :
    (∑ i, p i • outer (a i)).trace = 1 := by
  simp only [Matrix.trace_sum, trace_smul, outer_trace, ha, smul_eq_mul, mul_one, hp]

theorem weighted_square {p q c : I → ℝ} {C : ℝ}
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (hc : ∀ i, c i ^ 2 ≤ C * q i * p i) (f : I → ℝ) :
    (∑ i, c i * f i) ^ 2 ≤ C * ∑ i, q i * f i ^ 2 := by
  let v i := c i * f i / Real.sqrt (p i)
  have he i : c i * f i = Real.sqrt (p i) * v i :=
    (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne').symm
  rw [Finset.sum_congr rfl (fun i _ => he i)]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [Real.sq_sqrt (hp _).le, hp₁, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold v
  rw [div_pow, mul_pow, Real.sq_sqrt (hp i).le,
    div_le_iff₀ (hp i)]
  refine (mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)).trans_eq ?_
  ring

theorem outer_sum_le [Fintype U] {p q c : I → ℝ} {C : ℝ} (a : I → U → ℝ)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hC : 0 ≤ C)
    (hc : ∀ i, c i ^ 2 ≤ C * q i * p i) :
    outer (∑ i, c i • a i) ≤ C • ∑ i, q i • outer (a i) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((sum_outer_posSemidef a hq).smul hC).isHermitian.sub (outer_posSemidef _).isHermitian,
    fun x => ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, outer_eval]
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_sum, dotProduct_smul,
    outer_eval, smul_eq_mul]
  exact weighted_square hp hp₁ hc _

end UniqueCFT.Entropy.Mutual
end
