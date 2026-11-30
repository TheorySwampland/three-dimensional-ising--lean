module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Coordinate-plane rotations generate the proper orthogonal matrices in three dimensions. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- The matrix with block `[c, -s; s, c]` on the ordered coordinates `i, j`
and identity on the remaining coordinate. -/
def coordinatePlaneRotation (i j : Fin 3) (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun k l =>
  if k = i then
    if l = i then c else if l = j then -s else 0
  else if k = j then
    if l = i then s else if l = j then c else 0
  else if k = l then 1 else 0

/-- A rotation through angle `θ` in the ordered coordinate plane `i, j`. -/
def planeRotation (i j : Fin 3) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  coordinatePlaneRotation i j (Real.cos θ) (Real.sin θ)

theorem coordinatePlaneRotation_mulVec_left {i j : Fin 3} (hij : i ≠ j)
    (c s : ℝ) (x : Fin 3 → ℝ) :
    (coordinatePlaneRotation i j c s).mulVec x i = c * x i - s * x j := by
  have hrow (l : Fin 3) : coordinatePlaneRotation i j c s i l =
      (if l = i then c else 0) + (if l = j then -s else 0) := by
    by_cases hli : l = i
    · subst l
      simp [coordinatePlaneRotation, hij]
    · simp [coordinatePlaneRotation, hli]
  simp_rw [Matrix.mulVec, dotProduct, hrow, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [sub_eq_add_neg]

theorem coordinatePlaneRotation_mulVec_right {i j : Fin 3} (hij : i ≠ j)
    (c s : ℝ) (x : Fin 3 → ℝ) :
    (coordinatePlaneRotation i j c s).mulVec x j = s * x i + c * x j := by
  have hrow (l : Fin 3) : coordinatePlaneRotation i j c s j l =
      (if l = i then s else 0) + (if l = j then c else 0) := by
    by_cases hli : l = i
    · subst l
      simp [coordinatePlaneRotation, hij, Ne.symm hij]
    · simp [coordinatePlaneRotation, hli, Ne.symm hij]
  simp_rw [Matrix.mulVec, dotProduct, hrow, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp

theorem coordinatePlaneRotation_mulVec_other {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j)
    (c s : ℝ) (x : Fin 3 → ℝ) :
    (coordinatePlaneRotation i j c s).mulVec x k = x k := by
  simp_rw [Matrix.mulVec, dotProduct, coordinatePlaneRotation, ite_eq_right hki, ite_eq_right hkj,
    ite_mul, one_mul, zero_mul]
  simp

private theorem coordinatePlaneRotation_one {i j : Fin 3} (hij : i ≠ j) :
    coordinatePlaneRotation i j 1 0 = 1 := by
  ext k l
  rcases eq_or_ne k i with rfl | hki
  · simp [coordinatePlaneRotation, Matrix.one_apply, eq_comm]
  · rcases eq_or_ne k j with rfl | hkj
    · by_cases hli : l = i
      · subst l
        simp [coordinatePlaneRotation, hki]
      · simp [coordinatePlaneRotation, Matrix.one_apply, hki, hli, eq_comm]
    · simp [coordinatePlaneRotation, Matrix.one_apply, hki, hkj]

theorem planeRotation_zero {i j : Fin 3} (hij : i ≠ j) : planeRotation i j 0 = 1 := by
  simpa [planeRotation] using coordinatePlaneRotation_one hij

private theorem coordinatePlaneRotation_transpose {i j : Fin 3} (hij : i ≠ j) (c s : ℝ) :
    (coordinatePlaneRotation i j c s).transpose = coordinatePlaneRotation i j c (-s) := by
  ext k l
  rcases eq_or_ne k i with h | hki
  · subst k
    rcases eq_or_ne l i with h | hli
    · subst l
      simp [coordinatePlaneRotation]
    · rcases eq_or_ne l j with h | hlj
      · subst l
        simp [coordinatePlaneRotation, Ne.symm hij]
      · simp [coordinatePlaneRotation, hli, hlj]
  · rcases eq_or_ne k j with h | hkj
    · subst k
      rcases eq_or_ne l i with h | hli
      · subst l
        simp [coordinatePlaneRotation, hki]
      · rcases eq_or_ne l j with h | hlj
        · subst l
          simp [coordinatePlaneRotation, hki]
        · simp [coordinatePlaneRotation, hki, hli, hlj]
    · rcases eq_or_ne l i with h | hli
      · subst l
        simp [coordinatePlaneRotation, hki, hkj]
      · rcases eq_or_ne l j with h | hlj
        · subst l
          simp [coordinatePlaneRotation, hki, hkj, hli]
        · simp [coordinatePlaneRotation, hki, hkj, hli, hlj, eq_comm]

private theorem coordinatePlaneRotation_mul {i j : Fin 3} (hij : i ≠ j)
    (c s d t : ℝ) :
    coordinatePlaneRotation i j c s * coordinatePlaneRotation i j d t =
      coordinatePlaneRotation i j (c * d - s * t) (s * d + c * t) := by
  ext k l
  change (coordinatePlaneRotation i j c s).mulVec (fun a => coordinatePlaneRotation i j d t a l) k =
    coordinatePlaneRotation i j (c * d - s * t) (s * d + c * t) k l
  rcases eq_or_ne k i with h | hki
  · subst k
    rw [coordinatePlaneRotation_mulVec_left hij]
    rcases eq_or_ne l i with h | hli
    · subst l
      simp [coordinatePlaneRotation, Ne.symm hij]
    · rcases eq_or_ne l j with h | hlj
      · subst l
        simp [coordinatePlaneRotation, hli]
        ring
      · simp [coordinatePlaneRotation, hli, hlj, Ne.symm hij]
  · rcases eq_or_ne k j with h | hkj
    · subst k
      rw [coordinatePlaneRotation_mulVec_right hij]
      rcases eq_or_ne l i with h | hli
      · subst l
        simp [coordinatePlaneRotation, hki]
      · rcases eq_or_ne l j with h | hlj
        · subst l
          simp [coordinatePlaneRotation, hki, sub_eq_add_neg, add_comm]
        · simp [coordinatePlaneRotation, hki, hli, hlj]
    · rw [coordinatePlaneRotation_mulVec_other hki hkj]
      simp [coordinatePlaneRotation, hki, hkj]

theorem planeRotation_add {i j : Fin 3} (hij : i ≠ j) (θ φ : ℝ) :
    planeRotation i j (θ + φ) = planeRotation i j θ * planeRotation i j φ := by
  simp only [planeRotation, coordinatePlaneRotation_mul hij, Real.sin_add, Real.cos_add]

theorem coordinatePlaneRotation_orthogonal {i j : Fin 3} {c s : ℝ} (hij : i ≠ j)
    (h : c ^ 2 + s ^ 2 = 1) :
    (coordinatePlaneRotation i j c s).transpose * coordinatePlaneRotation i j c s = 1 := by
  rw [coordinatePlaneRotation_transpose hij, coordinatePlaneRotation_mul hij]
  have hc : c * c - -s * s = 1 := by simpa [pow_two, sub_neg_eq_add] using h
  have hs : -s * c + c * s = 0 := by ring
  rw [hc, hs, coordinatePlaneRotation_one hij]

theorem planeRotation_orthogonal {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    (planeRotation i j θ).transpose * planeRotation i j θ = 1 :=
  coordinatePlaneRotation_orthogonal hij (Real.cos_sq_add_sin_sq θ)

theorem coordinatePlaneRotation_det {i j : Fin 3} {c s : ℝ} (hij : i ≠ j)
    (h : c ^ 2 + s ^ 2 = 1) : (coordinatePlaneRotation i j c s).det = 1 := by
  rw [Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> (try contradiction) <;>
    norm_num [coordinatePlaneRotation, Fin.ext_iff] <;> nlinarith only [h]

theorem planeRotation_det {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    (planeRotation i j θ).det = 1 :=
  coordinatePlaneRotation_det hij (Real.cos_sq_add_sin_sq θ)

private theorem exists_cos_sin_of_sq_add_sq_eq_one {c s : ℝ}
    (h : c ^ 2 + s ^ 2 = 1) : ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc : |c| ≤ 1 := (sq_le_one_iff_abs_le_one c).mp (by linarith [sq_nonneg s])
  have hcos := Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2
  have hsin : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · exact ⟨Real.arccos c, hcos, hsin.trans (abs_of_nonneg hs)⟩
  · refine ⟨-Real.arccos c, (Real.cos_neg _).trans hcos, ?_⟩
    rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hs), neg_neg]

private theorem exists_coordinatePlaneRotation_of_first_column
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1) (hdet : Q.det = 1)
    (hcol : ∀ i, Q i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ Q = coordinatePlaneRotation 1 2 c s := by
  have h00 : Q 0 0 = 1 := by simpa using hcol 0
  have h10 : Q 1 0 = 0 := by simpa [Matrix.one_apply] using hcol 1
  have h20 : Q 2 0 = 0 := by simpa [Matrix.one_apply] using hcol 2
  have h01 : Q 0 1 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 1) hQ
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h00, h10, h20] using h
  have h02 : Q 0 2 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 2) hQ
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h00, h10, h20] using h
  have hnorm : Q 1 1 ^ 2 + Q 2 1 ^ 2 = 1 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 1 1) hQ
    simpa [Matrix.mul_apply, Fin.sum_univ_three, pow_two, h01] using h
  have horth : Q 1 1 * Q 1 2 + Q 2 1 * Q 2 2 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 1 2) hQ
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h01] using h
  have hblockDet : Q 1 1 * Q 2 2 - Q 2 1 * Q 1 2 = 1 := by
    simpa [Matrix.det_fin_three, h00, h10, h20, mul_comm] using hdet
  have h12 : Q 1 2 = -Q 2 1 := by
    linear_combination Q 1 1 * horth - Q 2 1 * hblockDet - Q 1 2 * hnorm
  have h22 : Q 2 2 = Q 1 1 := by
    linear_combination Q 2 1 * horth + Q 1 1 * hblockDet - Q 2 2 * hnorm
  refine ⟨Q 1 1, Q 2 1, hnorm, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordinatePlaneRotation, h00, h01, h02, h10, h12, h20, h22]

private theorem exists_normalize_pair (y z : ℝ) :
    ∃ r c s : ℝ, r ^ 2 = y ^ 2 + z ^ 2 ∧ c ^ 2 + s ^ 2 = 1 ∧ c * r = y ∧ s * r = z := by
  by_cases hzero : y = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hzero
    exact ⟨0, 1, 0, by norm_num⟩
  have hpos : 0 < y ^ 2 + z ^ 2 := by
    by_cases hy : y = 0
    · have hz : z ≠ 0 := fun hz => hzero ⟨hy, hz⟩
      simpa [hy] using sq_pos_of_ne_zero hz
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg z)
  let r := Real.sqrt (y ^ 2 + z ^ 2)
  have hr : r ^ 2 = y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨r, y / r, z / r, hr, ?_, div_mul_cancel₀ _ hr0, div_mul_cancel₀ _ hr0⟩
  rw [div_pow, div_pow, ← add_div, hr, div_self hpos.ne']

/-- Every proper orthogonal three-dimensional matrix is a product of three
coordinate-plane rotations, in the planes `(1, 2)`, `(0, 1)`, and `(1, 2)`. -/
theorem exists_planeRotation_product {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose * Q = 1) (hdet : Q.det = 1) :
    ∃ a b c : ℝ, Q = planeRotation 1 2 a * planeRotation 0 1 b * planeRotation 1 2 c := by
  let x := Q 0 0
  let y := Q 1 0
  let z := Q 2 0
  have hfirstNorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hQ
    simpa [x, y, z, Matrix.mul_apply, Fin.sum_univ_three, pow_two] using h
  obtain ⟨r, c, s, hr, hcs, hy, hz⟩ := exists_normalize_pair y z
  have hxr : x ^ 2 + r ^ 2 = 1 := by linarith
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  let L := coordinatePlaneRotation 1 2 c s
  let B := coordinatePlaneRotation 0 1 x r
  let A := L * B
  have hL := coordinatePlaneRotation_orthogonal h12 hcs
  have hB := coordinatePlaneRotation_orthogonal h01 hxr
  have hA : A.transpose * A = 1 := by
    simp only [A, Matrix.transpose_mul]
    rw [mul_assoc B.transpose, ← mul_assoc L.transpose, hL, one_mul, hB]
  have hAinv : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have hdetA : A.det = 1 := by
    simp only [A, L, B, Matrix.det_mul, coordinatePlaneRotation_det h12 hcs,
      coordinatePlaneRotation_det h01 hxr, mul_one]
  -- Match the first column by rotating the unit vector along coordinate 0.
  have hB0 : B 0 0 = x := by simp [B, coordinatePlaneRotation]
  have hB1 : B 1 0 = r := by simp [B, coordinatePlaneRotation]
  have hB2 : B 2 0 = 0 := by simp [B, coordinatePlaneRotation]
  have hAcol (i : Fin 3) : A i 0 = Q i 0 := by
    change L.mulVec (fun k => B k 0) i = Q i 0
    fin_cases i
    · change (coordinatePlaneRotation 1 2 c s).mulVec (fun k => B k 0) 0 = x
      rw [coordinatePlaneRotation_mulVec_other h01 (by decide), hB0]
    · change (coordinatePlaneRotation 1 2 c s).mulVec (fun k => B k 0) 1 = y
      rw [coordinatePlaneRotation_mulVec_left h12, hB1, hB2, mul_zero, sub_zero, hy]
    · change (coordinatePlaneRotation 1 2 c s).mulVec (fun k => B k 0) 2 = z
      rw [coordinatePlaneRotation_mulVec_right h12, hB1, hB2, mul_zero, add_zero, hz]
  -- The remaining proper orthogonal matrix fixes the first coordinate axis.
  let N := A.transpose * Q
  have hN : N.transpose * N = 1 := by
    simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [mul_assoc Q.transpose, ← mul_assoc A, hAinv, one_mul, hQ]
  have hNdet : N.det = 1 := by simp [N, Matrix.det_mul, hdetA, hdet]
  have hNcol (i : Fin 3) : N i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
    calc
      N i 0 = (A.transpose * A) i 0 := by simp only [N, Matrix.mul_apply, hAcol]
      _ = _ := by rw [hA]
  obtain ⟨d, t, hdt, hNrot⟩ := exists_coordinatePlaneRotation_of_first_column hN hNdet hNcol
  obtain ⟨α, hαc, hαs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hcs
  obtain ⟨β, hβc, hβs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hxr
  obtain ⟨γ, hγc, hγs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hdt
  refine ⟨α, β, γ, ?_⟩
  calc
    Q = A * N := by simp [N, ← mul_assoc, hAinv]
    _ = _ := by simp only [A, L, B, hNrot, planeRotation, hαc, hαs, hβc, hβs, hγc, hγs]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
