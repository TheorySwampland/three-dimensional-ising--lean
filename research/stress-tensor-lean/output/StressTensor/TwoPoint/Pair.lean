module

public import StressTensor.TwoPoint.Geometry

/-! The two-stress sector. Its transformation under similarities and
inversion follows by specializing the mixed primary law at (k,m) = (2,0). -/

@[expose] public section
noncomputable section
namespace StressTensor.TwoPoint

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

variable {K : MixedKernel} {Δ : ℝ}

def pair (K : MixedKernel) (x y : Point 2) (A B : Tensor) : ℝ :=
  K 2 0 ![x,y] Fin.elim0 ![A,B]

private theorem update_first (A B C : Tensor) :
    Function.update ![A,B] (0 : Fin 2) C = ![C,B] := by
  funext i
  fin_cases i <;> simp

private theorem update_second (A B C : Tensor) :
    Function.update ![A,B] (1 : Fin 2) C = ![A,C] := by
  funext i
  fin_cases i <;> simp

theorem pair_add_left (K : MixedKernel) (x y : Point 2) (A B C : Tensor) :
    pair K x y (A + B) C = pair K x y A C + pair K x y B C := by
  simpa only [pair, update_first] using
    (K 2 0 ![x,y] Fin.elim0).map_update_add ![0,C] 0 A B

theorem pair_smul_left (K : MixedKernel) (x y : Point 2) (c : ℝ) (A B : Tensor) :
    pair K x y (c • A) B = c * pair K x y A B := by
  simpa only [pair, update_first, RingHom.id_apply, smul_eq_mul] using
    (K 2 0 ![x,y] Fin.elim0).map_update_smul ![0,B] 0 c A

theorem pair_add_right (K : MixedKernel) (x y : Point 2) (A B C : Tensor) :
    pair K x y A (B + C) = pair K x y A B + pair K x y A C := by
  simpa only [pair, update_second] using
    (K 2 0 ![x,y] Fin.elim0).map_update_add ![A,0] 1 B C

theorem pair_smul_right (K : MixedKernel) (x y : Point 2) (c : ℝ) (A B : Tensor) :
    pair K x y A (c • B) = c * pair K x y A B := by
  simpa only [pair, update_second, RingHom.id_apply, smul_eq_mul] using
    (K 2 0 ![x,y] Fin.elim0).map_update_smul ![A,0] 1 c B

theorem pair_separated {x y : Point 2} (hxy : x ≠ y) : IsSeparated ![x,y] (m := 0) Fin.elim0 := by
  apply Fin.append_injective_iff.mpr
  refine ⟨?_, Function.injective_of_subsingleton _, fun _ j => Fin.elim0 j⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem pair_similarity (hp : IsPrimary Δ K) {x y : Point 2} (hxy : x ≠ y)
    {Q : Tensor} (hQ : Q.transpose * Q = 1) (v : Point 2) {r : ℝ} (hr : 0 < r)
    (A B : Tensor) :
    pair K (r • (Q *ᵥ x) + v) (r • (Q *ᵥ y) + v) (transform Q A) (transform Q B) =
      (r ^ 6)⁻¹ * pair K x y A B := by
  have h := (hp 2 0 ![x,y] Fin.elim0 (pair_separated hxy) ![A,B]).1 Q v r hQ hr
  have he : (fun i : Fin 2 => r • (Q *ᵥ ![x,y] i) + v) =
      ![r • (Q *ᵥ x) + v, r • (Q *ᵥ y) + v] := by
    funext i
    fin_cases i <;> rfl
  have h0 : (fun j : Fin 0 => r • (Q *ᵥ Fin.elim0 j) + v) = Fin.elim0 := by
    funext j
    exact Fin.elim0 j
  have hA : (fun i : Fin 2 => transform Q (![A,B] i)) = ![transform Q A, transform Q B] := by
    funext i
    fin_cases i <;> rfl
  have hpow : r ^ (-(3 * ((2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * Δ)) = (r ^ 6)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_num
  rw [he, h0, hA, hpow] at h
  exact h

theorem pair_inversion (hp : IsPrimary Δ K) {x y : Point 2} (hxy : x ≠ y)
    (hx : x ≠ 0) (hy : y ≠ 0) (A B : Tensor) :
    pair K ((radius x ^ 2)⁻¹ • x) ((radius y ^ 2)⁻¹ • y)
      (transform (inversionMatrix x) A) (transform (inversionMatrix y) B) =
      (radius x ^ 6 * radius y ^ 6) * pair K x y A B := by
  have h := (hp 2 0 ![x,y] Fin.elim0 (pair_separated hxy) ![A,B]).2
    (by intro i; fin_cases i <;> assumption) (fun j => Fin.elim0 j)
  have he : (fun i : Fin 2 => (radius (![x,y] i) ^ 2)⁻¹ • ![x,y] i) =
      ![(radius x ^ 2)⁻¹ • x, (radius y ^ 2)⁻¹ • y] := by
    funext i
    fin_cases i <;> rfl
  have h0 : (fun j : Fin 0 => (radius (Fin.elim0 j) ^ 2)⁻¹ • (Fin.elim0 j : Point 2)) =
      Fin.elim0 := by
    funext j
    exact Fin.elim0 j
  have hA : (fun i : Fin 2 => transform (inversionMatrix (![x,y] i)) (![A,B] i)) =
      ![transform (inversionMatrix x) A, transform (inversionMatrix y) B] := by
    funext i
    fin_cases i <;> rfl
  rw [he, h0, hA] at h
  simpa only [pair, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h

theorem pair_along_axis (hp : IsPrimary Δ K) (x : Point 2) {r : ℝ} (hr : 0 < r)
    (A B : Tensor) :
    pair K x (r • axis + x) A B = (r ^ 6)⁻¹ * pair K 0 axis A B := by
  simpa only [one_mulVec, smul_zero, zero_add, transform_id] using
    pair_similarity hp axis_ne.symm (Q := 1) (by simp) x hr A B

/-- The reflection at the second slot converts the conformal two-point
pairing into a rotational pairing on the two polarization matrices. -/
def tangentPair (K : MixedKernel) (A B : Tensor) : ℝ :=
  pair K 0 axis A (transform (inversionMatrix axis) B)

theorem tangent_stabilizer (hp : IsPrimary Δ K) {Q : Tensor}
    (hQ : Q.transpose * Q = 1) (hx : Q *ᵥ axis = axis) (A B : Tensor) :
    tangentPair K (transform Q A) (transform Q B) = tangentPair K A B := by
  have he := reflection_transport hQ axis B
  rw [hx] at he
  unfold tangentPair
  rw [he]
  simpa only [mulVec_zero, hx, one_smul, add_zero, one_pow, inv_one, one_mul] using
    pair_similarity hp axis_ne.symm hQ 0 zero_lt_one A (transform (inversionMatrix axis) B)

end StressTensor.TwoPoint
end
