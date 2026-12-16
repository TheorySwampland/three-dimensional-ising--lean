module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring

/-!
# Overlap of two conditional unit vectors

If rescalings of two positive unit vectors are each within a factor C
of a common vector, the two-by-two comparison bounds the reciprocal
overlap by C squared.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

variable {U : Type*} {C : ℝ} {a b w : U → ℝ}

/-- Comparability after a single scalar rescaling of the vector. -/
def ComparableVector (C : ℝ) (a w : U → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ u, w u ≤ C * (d * a u) ∧ d * a u ≤ C * w u

theorem ComparableVector.cross (ha : ComparableVector C a w) (hb : ComparableVector C b w)
    (hC : 0 ≤ C) (hb₀ : ∀ i, 0 ≤ b i) (u v : U) :
    a u * b v ≤ (C ^ 2) ^ 2 * (a v * b u) := by
  obtain ⟨d, hd, hl⟩ := ha
  obtain ⟨e, he, hr⟩ := hb
  have h₁ : d * a u ≤ C ^ 2 * (e * b u) :=
    (hl u).2.trans ((mul_le_mul_of_nonneg_left (hr u).1 hC).trans_eq (by ring))
  have h₂ : e * b v ≤ C ^ 2 * (d * a v) :=
    (hr v).2.trans ((mul_le_mul_of_nonneg_left (hl v).1 hC).trans_eq (by ring))
  apply le_of_mul_le_mul_left _ (mul_pos hd he)
  calc
    _ = (d * a u) * (e * b v) := by ring
    _ ≤ (C ^ 2 * (e * b u)) * (C ^ 2 * (d * a v)) :=
      mul_le_mul h₁ h₂ (mul_nonneg he.le (hb₀ _))
        (mul_nonneg (sq_nonneg _) (mul_nonneg he.le (hb₀ _)))
    _ = _ := by ring

theorem ComparableVector.overlap [Fintype U]
    (ha : ComparableVector C a w) (hb : ComparableVector C b w)
    (hC : 0 ≤ C) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i)
    (ha₁ : ∑ u, a u ^ 2 = 1) (hb₁ : ∑ u, b u ^ 2 = 1) :
    1 ≤ C ^ 2 * (a ⬝ᵥ b) := by
  have hd : 0 ≤ a ⬝ᵥ b := Finset.sum_nonneg fun u _ => mul_nonneg (ha₀ u) (hb₀ u)
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (sq_nonneg _) hd)).mp
  rw [mul_pow, sq (a ⬝ᵥ b)]
  calc
    _ = (∑ u, a u ^ 2) * (∑ v, b v ^ 2) := by rw [ha₁, hb₁, sq]
    _ ≤ _ := by
      unfold dotProduct
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_pow, sq]
      exact (mul_le_mul_of_nonneg_left (ha.cross hb hC hb₀ u v)
        (mul_nonneg (ha₀ _) (hb₀ _))).trans_eq (by ring)

end UniqueCFT.Entropy.Mutual
end
