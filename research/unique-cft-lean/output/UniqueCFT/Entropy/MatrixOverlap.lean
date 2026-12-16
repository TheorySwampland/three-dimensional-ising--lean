module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overlap deficit for a decomposition of a positive matrix

A positive summand has a fraction of the diagonal mass at each index.
If an off-diagonal entry almost saturates the Gram bound, the two
fractions must be close. The estimate also treats complex summands of
a real density matrix.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι]

theorem complexLift_posSemidef {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    (A.map Complex.ofReal).PosSemidef := by
  classical
  let B := CFC.sqrt A
  have he : B * Bᴴ = A := by
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A h.nonneg]
  have hc : A.map Complex.ofReal = B.map Complex.ofReal * (B.map Complex.ofReal)ᴴ := by
    rw [← he]
    ext i j
    simp [Matrix.mul_apply]
  exact hc.symm ▸ Matrix.posSemidef_self_mul_conjTranspose _

theorem norm_entry_le {A : Matrix ι ι ℂ} (h : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ≤ Real.sqrt (A i i).re * Real.sqrt (A j j).re := by
  classical
  let B := CFC.sqrt A
  have he : B * Bᴴ = A := by
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A h.nonneg]
  have hd (k : ι) : (A k k).re = ∑ l, ‖B k l‖ ^ 2 := by
    rw [← he]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hd, hd, ← he, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [Matrix.conjTranspose_apply, norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun k => ‖B i k‖) (fun k => ‖B j k‖)

/-- The loss of overlap between two binary probability vectors
controls the squared difference of their first probabilities. -/
private theorem binary_overlap {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (u - v) ^ 2 ≤ 8 * (1 - (Real.sqrt u * Real.sqrt v +
      Real.sqrt (1 - u) * Real.sqrt (1 - v))) := by
  have hu₁ : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu'
  have hv₁ : Real.sqrt v ≤ 1 := by simpa using Real.sqrt_le_sqrt hv'
  have hsum : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have he : u - v = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  calc
    _ = (Real.sqrt u - Real.sqrt v) ^ 2 * (Real.sqrt u + Real.sqrt v) ^ 2 := by
      rw [he, mul_pow]
    _ ≤ (Real.sqrt u - Real.sqrt v) ^ 2 * 2 ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ _ := by
      nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt (sub_nonneg.mpr hu'),
        Real.sq_sqrt (sub_nonneg.mpr hv'), sq_nonneg (Real.sqrt (1 - u) - Real.sqrt (1 - v))]

/-- Pointwise estimate for a pair of outcomes with total exterior
probability t. No inverse minimum probability occurs in the bound. -/
theorem overlap_deficit_bound {a b p q t z : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpt : p ≤ t) (hqt : q ≤ t) (ha : 0 ≤ a) (hap : a ≤ p) (hb : 0 ≤ b) (hbq : b ≤ q)
    (hz : z ≤ Real.sqrt a * Real.sqrt b + Real.sqrt (p - a) * Real.sqrt (q - b)) :
    |(a * q - p * b) / t| ≤
      Real.sqrt t * Real.sqrt (8 * (Real.sqrt p * Real.sqrt q - z)) := by
  let u := a / p
  let v := b / q
  let m := Real.sqrt p * Real.sqrt q
  have ht := hp.trans_le hpt
  have hu : 0 ≤ u := div_nonneg ha hp.le
  have hv : 0 ≤ v := div_nonneg hb hq.le
  have hu' : u ≤ 1 := (div_le_one hp).mpr hap
  have hv' : v ≤ 1 := (div_le_one hq).mpr hbq
  have hm : 0 < m := mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hq)
  have hmt : m ≤ t := by
    exact (mul_le_mul (Real.sqrt_le_sqrt hpt) (Real.sqrt_le_sqrt hqt)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ht.le)
  have he : p * q = m ^ 2 := by
    rw [show m = _ from rfl, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  have hs : z ≤ m * (Real.sqrt u * Real.sqrt v +
      Real.sqrt (1 - u) * Real.sqrt (1 - v)) := by
    refine hz.trans (le_of_eq ?_)
    have h₁ : p * u = a := mul_div_cancel₀ _ hp.ne'
    have h₂ : q * v = b := mul_div_cancel₀ _ hq.ne'
    have h₃ : p * (1 - u) = p - a := by rw [mul_sub, mul_one, h₁]
    have h₄ : q * (1 - v) = q - b := by rw [mul_sub, mul_one, h₂]
    rw [← h₃, ← h₄, ← h₁, ← h₂, Real.sqrt_mul hp.le, Real.sqrt_mul hq.le,
      Real.sqrt_mul hp.le, Real.sqrt_mul hq.le]
    unfold m
    ring
  have hd : (u - v) ^ 2 * m ≤ 8 * (m - z) := by
    linarith only [hs, mul_le_mul_of_nonneg_right (binary_overlap hu hu' hv hv') hm.le]
  have hd₀ : 0 ≤ 8 * (m - z) := (mul_nonneg (sq_nonneg _) hm.le).trans hd
  calc
    _ = (p * q / t) * |u - v| := by
      rw [← abs_of_nonneg (show 0 ≤ p * q / t by positivity), ← abs_mul]
      congr 1
      unfold u v
      field_simp
    _ ≤ m * |u - v| := by
      refine mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mpr ?_) (abs_nonneg _)
      rw [he, sq]
      exact mul_le_mul_of_nonneg_left hmt hm.le
    _ ≤ _ := by
      rw [← Real.sqrt_mul ht.le]
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, sq_abs]
      exact (show m ^ 2 * (u - v) ^ 2 = m * ((u - v) ^ 2 * m) by ring).le.trans
        ((mul_le_mul_of_nonneg_left hd hm.le).trans (mul_le_mul_of_nonneg_right hmt hd₀))

end UniqueCFT.Entropy
end
