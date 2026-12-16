module

public import UniqueCFT.Field.SimilarityLaw
public import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Similarity covariance fixes the shape of a two-point kernel up to one
coefficient. The orthogonal map between equal-length vectors is a reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

/-- Equal-length vectors in Euclidean coordinates lie on a common orthogonal orbit. -/
theorem exists_orthogonal_of_dotProduct_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (h : u ⬝ᵥ u = v ⬝ᵥ v) :
    ∃ Q : Matrix ι ι ℝ, Q.transpose * Q = 1 ∧ Q.mulVec u = v := by
  by_cases huv : u = v
  · exact ⟨1, by simp, by simp [huv]⟩
  let z := u - v
  let t : ℝ := 2 / (z ⬝ᵥ z)
  have hz : z ⬝ᵥ z ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr huv)
  have hu : 2 * (z ⬝ᵥ u) = z ⬝ᵥ z := by
    simp only [z, sub_dotProduct, dotProduct_sub, h, dotProduct_comm v u]
    ring
  have ht : t * (z ⬝ᵥ z) = 2 := div_mul_cancel₀ _ hz
  have ht' : t * (z ⬝ᵥ u) = 1 := by
    unfold t
    rw [div_mul_eq_mul_div, hu, div_self hz]
  let P := t • vecMulVec z z
  have hP : P.transpose = P := by simp only [P, transpose_smul, transpose_vecMulVec]
  have hP₂ : P * P = P + P := by
    unfold P
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      smul_smul t (z ⬝ᵥ z), ht, two_smul, smul_add]
  have hPu : P.mulVec u = z := by
    have hV : (vecMulVec z z).mulVec u = (z ⬝ᵥ u) • z := by
      funext i
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, mul_assoc, mul_comm (z i)]
    unfold P
    rw [smul_mulVec, hV, smul_smul, ht', one_smul]
  refine ⟨1 - P, ?_, ?_⟩
  · rw [transpose_sub, transpose_one, hP, sub_mul, one_mul, mul_sub, mul_one, hP₂]
    abel
  · rw [sub_mulVec, one_mulVec, hPu]
    exact sub_sub_cancel u v

/-- In Euclidean coordinates the squared radius equals the dot product. -/
theorem radius_sq_eq_dotProduct (u : Point 2) : radius u ^ 2 = u ⬝ᵥ u := by
  unfold radius
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [dotProduct, sq]

/-- A nonzero displacement has positive radius. -/
theorem radius_pos_of_ne (u : Point 2) (hu : u ≠ 0) : 0 < radius u := by
  apply lt_of_le_of_ne (Real.sqrt_nonneg _)
  intro h
  change 0 = radius u at h
  exact hu (dotProduct_self_eq_zero.mp (by rw [← radius_sq_eq_dotProduct, ← h, zero_pow (by decide)]))

/-- An orthogonal matrix carries a unit vector to any normalized direction. -/
theorem exists_orthogonal_direction {u : Point 2} (hu : radius u = 1)
    {v : Point 2} (hv : v ≠ 0) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 ∧ radius v • Q.mulVec u = v := by
  have hr := (radius_pos_of_ne v hv).ne'
  have he : u ⬝ᵥ u = ((radius v)⁻¹ • v) ⬝ᵥ ((radius v)⁻¹ • v) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← radius_sq_eq_dotProduct, ← radius_sq_eq_dotProduct, hu]
    field_simp
  obtain ⟨Q, hQ, h⟩ := exists_orthogonal_of_dotProduct_eq u _ he
  exact ⟨Q, hQ, by rw [h, smul_inv_smul₀ hr]⟩

variable {Δ : ℝ} {K : CorrelationKernel}

/-- A similarity transports the two-point value at a unit displacement
to any distinct ordered pair. Only the two-point similarity law is used. -/
theorem SimilarityCovariant.two_point_formula (h : SimilarityCovariant Δ K)
    {u : Point 2} (hu : radius u = 1) (x y : Point 2) (hxy : x ≠ y) :
    K 2 ![x, y] = radius (x - y) ^ (-2 * Δ) * K 2 ![u, 0] := by
  have hne : u ≠ 0 := by
    intro hzero
    simp [hzero, radius] at hu
  have hi : Function.Injective ![u, (0 : Point 2)] := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨Q, hQ, hdir⟩ := exists_orthogonal_direction hu (sub_ne_zero.mpr hxy)
  have hp := h 2 ![u, 0] hi Q y (radius (x - y)) hQ
    (radius_pos_of_ne _ (sub_ne_zero.mpr hxy))
  have hp' : (fun i => radius (x - y) • Q.mulVec (![u, 0] i) + y) = ![x, y] := by
    funext i
    fin_cases i <;> simp [hdir]
  simpa only [hp', Nat.cast_ofNat] using hp

/-- One positive separated two-point value suffices to fix the continuum unit. -/
theorem SimilarityCovariant.exists_unit_two_point (h : SimilarityCovariant Δ K)
    (hp : ∃ x y : Point 2, x ≠ y ∧ 0 < K 2 ![x, y]) :
    ∃ c : ℝ, 0 < c ∧ HasUnitTwoPointFunction Δ (fun n x => c ^ n * K n x) := by
  let e : Point 2 := ![1, 0, 0]
  have he : radius e = 1 := by norm_num [radius, e, Fin.sum_univ_succ]
  have ha : 0 < K 2 ![e, 0] := by
    obtain ⟨x, y, hxy, hpos⟩ := hp
    rw [h.two_point_formula he x y hxy] at hpos
    exact pos_of_mul_pos_right hpos (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨(Real.sqrt (K 2 ![e, 0]))⁻¹, by positivity, ?_⟩
  intro x y hxy
  dsimp only
  rw [h.two_point_formula he x y hxy, inv_pow, Real.sq_sqrt ha.le,
    mul_left_comm, inv_mul_cancel₀ ha.ne', mul_one]

end UniqueCFT
end
