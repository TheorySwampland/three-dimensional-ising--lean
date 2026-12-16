module

public import Mathlib.Analysis.Matrix.Order
public import UniqueCFT.Entropy.MatrixWord
import Mathlib.Tactic.NoncommRing

/-!
# Uniform contractions from arbitrary real trial matrices

The rational transform X (1 + (Xᵀ X)^(k+1))⁻¹ is contractive for
every k. Its error on a vector is controlled by the corresponding
power of the Gram matrix. This allows a uniform operator norm bound
even if the initial trial words carry unrelated bounds.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {U : Type*} [Fintype U] [DecidableEq U]

private theorem gram_norm_le_one {X : Matrix U U ℝ} (h : (1 - Xᵀ * X).PosSemidef) :
    ‖X‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have he : 0 ≤ v.ofLp ⬝ᵥ ((1 - Xᵀ * X) *ᵥ v.ofLp) := by
    simpa only [star_trivial] using h.dotProduct_mulVec_nonneg v.ofLp
  rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose] at he
  simp only [dotProduct, ← sq] at he
  exact he

namespace MatrixCutoff

/-- Geometric summation gives the order bound G ≤ 1 + G^(k+1). -/
private theorem gram_power {G : Matrix U U ℝ} (hG : G.PosSemidef) (k : ℕ) :
    (1 + G ^ (k+1) - G).PosSemidef := by
  have hsum : (∑ i ∈ Finset.range k, G ^ i).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ => (hG.pow i).nonneg)
  have h := (hG.pow k).add (hsum.conjTranspose_mul_mul_same (G - 1))
  rw [conjTranspose_sub, hG.isHermitian.eq, conjTranspose_one, mul_geom_sum] at h
  convert h using 1
  rw [pow_succ]
  noncomm_ring

private theorem gram_square {G : Matrix U U ℝ} (hG : G.PosSemidef) (k : ℕ) :
    ((1 + G ^ (k+1))ᴴ * (1 + G ^ (k+1)) - G).PosSemidef := by
  have h := hG.pow (k+1)
  rw [conjTranspose_add, conjTranspose_one, h.isHermitian.eq]
  convert (gram_power hG k).add (h.add (h.pow 2)) using 1
  noncomm_ring

omit [DecidableEq U] in
private theorem gram (X : Matrix U U ℝ) : (Xᵀ * X).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

def denominator (X : Matrix U U ℝ) (k : ℕ) := 1 + (Xᵀ * X) ^ (k+1)

theorem invertible_det (X : Matrix U U ℝ) (k : ℕ) :
    IsUnit (denominator X k).det :=
  (PosDef.one.add_posSemidef ((gram X).pow (k+1))).det_pos.ne'.isUnit

def cut (X : Matrix U U ℝ) (k : ℕ) := X * (denominator X k)⁻¹

theorem cut_norm (X : Matrix U U ℝ) (k : ℕ) : ‖cut X k‖ ≤ 1 := by
  let A := denominator X k
  have ha : A * A⁻¹ = 1 := mul_nonsing_inv A (invertible_det X k)
  have hs : (Aᴴ * A - Xᵀ * X).PosSemidef := gram_square (gram X) k
  have h := hs.conjTranspose_mul_mul_same A⁻¹
  rw [mul_sub, sub_mul, ← mul_assoc, ← conjTranspose_mul, ha, conjTranspose_one,
    one_mul, ha, ← mul_assoc, ← conjTranspose_eq_transpose_of_trivial X,
    ← conjTranspose_mul, mul_assoc, conjTranspose_eq_transpose_of_trivial] at h
  exact gram_norm_le_one h

theorem cut_error (X : Matrix U U ℝ) (k : ℕ) :
    X - cut X k = cut X k * (Xᵀ * X) ^ (k+1) := by
  have he : cut X k * denominator X k = X := by
    rw [cut, mul_assoc, nonsing_inv_mul _ (invertible_det X k), mul_one]
  rw [denominator, mul_add, mul_one] at he
  exact sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))

theorem cut_transpose (X : Matrix U U ℝ) (k : ℕ) : (cut X k)ᵀ = cut Xᵀ k := by
  have hs : (denominator X k)ᵀ = denominator X k := by
    rw [denominator, transpose_add, transpose_one, transpose_pow, transpose_mul,
      transpose_transpose]
  have hm : denominator X k * Xᵀ = Xᵀ * denominator Xᵀ k := by
    rw [denominator, denominator, transpose_transpose, add_mul, mul_add, one_mul,
      mul_one, mul_pow_mul]
  rw [cut, cut, transpose_mul, transpose_nonsing_inv, hs]
  calc
    _ = (denominator X k)⁻¹ * Xᵀ * (denominator Xᵀ k * (denominator Xᵀ k)⁻¹) := by
      rw [mul_nonsing_inv _ (invertible_det Xᵀ k), mul_one]
    _ = _ := by
      rw [← mul_assoc, mul_assoc _ Xᵀ, ← hm, ← mul_assoc,
        nonsing_inv_mul _ (invertible_det X k), one_mul]

open Mutual

variable {S L : Type*} [DecidableEq L] (e : U ≃ S × L)

omit [Fintype U] in
theorem readOn_one : readOn e (1 : Matrix U U ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [readOn_apply]
  simp [readOn_apply, h]

omit [DecidableEq U] in
theorem readOn_product {X Y : Matrix U U ℝ} (hX : readOn e X = X) (hY : readOn e Y = Y) :
    readOn e (X * Y) = X * Y := by
  have h := readOn_mul_left e X Y
  rwa [hX, hY] at h

theorem readOn_power {X : Matrix U U ℝ} (hX : readOn e X = X) (k : ℕ) :
    readOn e (X ^ k) = X ^ k := by
  induction k with
  | zero => rw [pow_zero, readOn_one]
  | succ k ih => rw [pow_succ]; exact readOn_product e ih hX

theorem readOn_inverse {X : Matrix U U ℝ} (hX : readOn e X = X) (hu : IsUnit X.det) :
    readOn e X⁻¹ = X⁻¹ := by
  have h := readOn_mul_left e X X⁻¹
  rw [hX, mul_nonsing_inv _ hu, readOn_one] at h
  calc
    _ = (X⁻¹ * X) * readOn e X⁻¹ := by rw [nonsing_inv_mul _ hu, one_mul]
    _ = _ := by rw [mul_assoc, ← h, mul_one]

/-- A trial preserving a measured register still preserves it after cutoff. -/
theorem readOn_cut {X : Matrix U U ℝ} (hX : readOn e X = X) (k : ℕ) :
    readOn e (cut X k) = cut X k := by
  apply readOn_product e hX
  apply readOn_inverse e _ (invertible_det X k)
  have ht : readOn e Xᵀ = Xᵀ := by rw [readOn_transpose, hX]
  rw [denominator, readOn_add, readOn_one, readOn_power e (readOn_product e ht hX)]

end MatrixCutoff
end UniqueCFT.Entropy
end
