module

public import UniqueCFT.Selection.ChartWardPassBound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative positivity for a paired readout and its push to a
quotient. Columns use the Euclidean norm induced by the Frobenius norm
on a matrix with one column. The compressed form may be nonsymmetric. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open scoped Matrix Matrix.Norms.Frobenius

abbrev Column (ι : Type*) := Matrix ι Unit ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def form (H : Matrix ι ι ℝ) (x : Column ι) : ℝ := (xᵀ * H * x) () ()

/-- Lower bound on the symmetric part of a real matrix. -/
def QuadraticLower (H : Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  ∀ x : Column ι, μ * ‖x‖ ^ 2 ≤ form H x

theorem form_bound (H : Matrix ι ι ℝ) (x : Column ι) :
    |form H x| ≤ ‖x‖ * ‖H * x‖ := by
  have h := Matrix.frobenius_norm_mul xᵀ (H * x)
  rw [Matrix.frobenius_norm_transpose] at h
  rw [form, Matrix.mul_assoc, ← Real.norm_eq_abs]
  exact (Matrix.norm_apply_le_frobenius_norm _ _ _).trans h

variable {H U : Matrix ι ι ℝ} {μ ν K : ℝ}

theorem QuadraticLower.norm_mul (h : QuadraticLower H μ) (x : Column ι) :
    μ * ‖x‖ ≤ ‖H * x‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hx
  have hle := (h x).trans ((le_abs_self _).trans (form_bound H x))
  rwa [mul_comm ‖x‖, pow_two, ← mul_assoc] at hle

theorem QuadraticLower.isUnit [DecidableEq ι] (h : QuadraticLower H μ) (hμ : 0 < μ) :
    IsUnit H := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hle := h.norm_mul (Matrix.replicateCol Unit (x - y))
  rw [← Matrix.replicateCol_mulVec, Matrix.mulVec_sub, hxy, sub_self,
    (Matrix.replicateCol_eq_zero _).mpr rfl, norm_zero] at hle
  have hz := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hμ)
  exact sub_eq_zero.mp ((Matrix.replicateCol_eq_zero _).mp hz)

private theorem norm_squared (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.sq_sqrt (by positivity)

theorem norm_squared_columns (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = ∑ j, ‖Matrix.replicateCol Unit (A.col j)‖ ^ 2 := by
  simp only [norm_squared, Fintype.sum_unique, Matrix.replicateCol_apply, Matrix.col_apply]
  rw [Finset.sum_comm]

/-- The bound for columns also holds for a rectangular array of columns. -/
theorem QuadraticLower.norm_product (h : QuadraticLower H μ) (hμ : 0 ≤ μ)
    (A : Matrix ι κ ℝ) : μ * ‖A‖ ≤ ‖H * A‖ := by
  rw [← sq_le_sq₀ (mul_nonneg hμ (norm_nonneg _)) (norm_nonneg _), mul_pow,
    norm_squared_columns, norm_squared_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hμ (norm_nonneg _))
    (h.norm_mul (Matrix.replicateCol Unit (A.col j))) 2

theorem QuadraticLower.inverse_bound [DecidableEq ι] (h : QuadraticLower H μ)
    (hμ : 0 < μ) (hu : H * U = 1) : ‖U‖ ≤ ‖(1 : Matrix ι ι ℝ)‖ / μ := by
  rw [le_div_iff₀ hμ, mul_comm, ← hu]
  exact h.norm_product hμ.le U

theorem QuadraticLower.inverse [DecidableEq ι] (h : QuadraticLower H μ) (hμ : 0 ≤ μ)
    (hu : H * U = 1) (hK : 0 < K) (hH : ‖H‖ ≤ K) :
    QuadraticLower U (μ * (K⁻¹) ^ 2) := by
  intro x
  have hux : H * (U * x) = x := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hlow : K⁻¹ * ‖x‖ ≤ ‖U * x‖ := by
    rw [inv_mul_le_iff₀ hK]
    have hle := (Matrix.frobenius_norm_mul H (U * x)).trans
      (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
    rwa [hux] at hle
  have hform : form H (U * x) = form U x := by
    rw [form, Matrix.mul_assoc, hux, form, Matrix.mul_assoc]
    exact congrArg (fun M : Matrix Unit Unit ℝ => M () ())
      (show (U * x)ᵀ * x = xᵀ * (U * x) by
        ext
        simp [Matrix.mul_apply, mul_comm])
  rw [mul_assoc, ← mul_pow, ← hform]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (inv_nonneg.mpr hK.le) (norm_nonneg _)) hlow 2) hμ).trans (h _)

theorem QuadraticLower.pullback (h : QuadraticLower H μ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {E : Matrix ι κ ℝ} (hE : ∀ x : Column κ, ν * ‖x‖ ≤ ‖E * x‖) :
    QuadraticLower (pairing E H E) (μ * ν ^ 2) := by
  intro x
  have hform : form (pairing E H E) x = form H (E * x) := by
    simp only [form, pairing, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hform, mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hν (norm_nonneg _)) (hE x) 2) hμ).trans (h _)

/-- Positivity persists for two distinct but sufficiently close readouts. -/
theorem QuadraticLower.perturb (h : QuadraticLower H μ) (U : Matrix ι ι ℝ) :
    QuadraticLower U (μ - ‖U - H‖) := by
  intro x
  have hdiff : form (U - H) x = form U x - form H x := by
    rw [form, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    rfl
  have hb := (neg_le_abs (form (U - H) x)).trans ((form_bound _ _).trans
    (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)))
  rw [hdiff] at hb
  linarith only [h x, hb]

theorem QuadraticLower.compressed (h : QuadraticLower H μ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {E : Matrix ι κ ℝ} (hE : ∀ x : Column κ, ν * ‖x‖ ≤ ‖E * x‖) (C : Matrix ι κ ℝ) :
    QuadraticLower (pairing C H E) (μ * ν ^ 2 - ‖C - E‖ * ‖H‖ * ‖E‖) := by
  intro x
  have hdiff : pairing C H E - pairing E H E = pairing (C - E) H E := by
    rw [pairing, pairing, pairing, Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul]
  have hle := (h.pullback hμ hν hE).perturb (pairing C H E) x
  rw [hdiff] at hle
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (norm_pairing _ _ _) _) (sq_nonneg _)).trans hle

/-- A bounded right inverse suffices for a positive lower bound on the
induced inverse pairing, even for a redundant label system. -/
theorem QuadraticLower.push [DecidableEq κ] (h : QuadraticLower H μ) (hμ : 0 ≤ μ)
    {W : Matrix κ ι ℝ} {V : Matrix ι κ ℝ} (hv : W * V = 1)
    (hK : 0 < K) (hV : ‖V‖ ≤ K) :
    QuadraticLower (ChartWard.push W H) (μ * (K⁻¹) ^ 2) := by
  have heq : ChartWard.push W H = pairing Wᵀ H Wᵀ := by simp [ChartWard.push, pairing]
  rw [heq]
  apply h.pullback hμ (inv_nonneg.mpr hK.le)
  intro x
  rw [inv_mul_le_iff₀ hK]
  have hle := Matrix.frobenius_norm_mul Vᵀ (Wᵀ * x)
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hv, Matrix.transpose_one, Matrix.one_mul,
    Matrix.frobenius_norm_transpose] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))

end UniqueCFT.Selection.ChartWard
end
