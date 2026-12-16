module

public import UniqueCFT.Entropy.Kosaki.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Resolvent bounds for the optimal value. A scalar multiple of the
first density has a scalar optimal test, including in the singular case. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix SSA
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {ρ σ χ : Matrix ι ι ℝ} {t K a : ℝ}

/-- Increasing the reference density decreases each objective. -/
theorem objective_antitone (h : σ ≤ χ) (ρ : Matrix ι ι ℝ) (t : ℝ)
    (X : Matrix ι ι ℝ) : objective ρ χ t X ≤ objective ρ σ t X := by
  have hp := ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same X).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.sub_mul, trace_sub] at hp
  unfold objective
  linarith

variable [DecidableEq ι]

theorem value_antitone (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : σ ≤ χ) (ht : 0 < t) : value ρ χ t ≤ value ρ σ t :=
  ciSup_le fun X => (objective_antitone h ρ t X).trans (objective_le_value hρ hσ ht X)

/-- The scalar maximizer when the reference is a multiple of the density. -/
theorem value_smul_self (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (ha : 0 ≤ a)
    (ht : 0 < t) : value ρ (a • ρ) t = 1 / (a + t) := by
  let D := Resolution.spectral hρ
  let E := Resolution.spectral (hρ.smul ha)
  let X := (1 / (a + t)) • (1 : Matrix ι ι ℝ)
  have he : (a • ρ) * X + t • (X * ρ) = ρ := by
    simp only [X, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, ← add_smul]
    rw [mul_comm _ a, ← add_mul, mul_one_div_cancel (add_pos_of_nonneg_of_pos ha ht).ne', one_smul]
  rw [← objective_eq_value D E ht he, objective_eq_trace D E he]
  simp only [X, Matrix.mul_smul, trace_smul, hr, smul_eq_mul, mul_one]

theorem value_ge (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef)
    (hr : ρ.trace = 1) (hs : χ.trace = 1) (ht : 0 < t) :
    1 / (1 + t) ≤ value ρ χ t := by
  refine le_trans ?_ (objective_le_value hρ hχ ht ((1 / (1 + t)) • (1 : Matrix ι ι ℝ)))
  simp only [objective, transpose_smul, transpose_one, Matrix.mul_smul,
    trace_smul, hr, hs, smul_eq_mul, mul_one]
  field_simp
  linarith

theorem value_le_of_lower (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (ha : 0 ≤ a)
    (hlo : a • ρ ≤ χ) (ht : 0 < t) : value ρ χ t ≤ 1 / (a + t) := by
  rw [← value_smul_self hρ hr ha ht]
  exact value_antitone hρ (hρ.smul ha) hlo ht

theorem value_le (hρ : ρ.PosSemidef) (hχ : χ.PosSemidef)
    (hr : ρ.trace = 1) (ht : 0 < t) : value ρ χ t ≤ 1 / t := by
  have hlo : (0 : ℝ) • ρ ≤ χ := by rw [zero_smul]; exact hχ.nonneg
  simpa only [zero_add] using value_le_of_lower hρ hr le_rfl hlo ht

theorem value_le_of_domination (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (hK : 0 < K) (hdom : ρ ≤ K • χ) (ht : 0 < t) : value ρ χ t ≤ K := by
  have hlo : K⁻¹ • ρ ≤ χ := by
    apply Matrix.le_iff.mpr
    have h := (Matrix.le_iff.mp hdom).smul (inv_nonneg.mpr hK.le)
    rwa [smul_sub, inv_smul_smul₀ hK.ne'] at h
  refine (value_le_of_lower hρ hr (inv_nonneg.mpr hK.le) hlo ht).trans ?_
  rw [div_le_iff₀ (by positivity), mul_add, mul_inv_cancel₀ hK.ne']
  exact le_add_of_nonneg_right (mul_nonneg hK.le ht.le)

/-- Domination prevents a positive spectral weight from probing a zero
eigenvalue of the reference density. -/
theorem weight_support (D : Resolution ρ) (E : Resolution χ) (hdom : ρ ≤ K • χ) :
    ∀ i j, D.weight E i j ≠ 0 → 0 < E.val i := by
  intro i j hw
  have hp := ((Matrix.le_iff.mp hdom).conjTranspose_mul_mul_same E.U).diag_nonneg (i := i)
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, E.diagonalize, Matrix.sub_apply, Matrix.smul_apply,
    diagonal_apply_eq, smul_eq_mul, ← D.sum_row E i] at hp
  have h := (D.weight_nonneg E i j).lt_of_ne hw.symm
  have hsum := h.trans_le (Finset.single_le_sum (fun k _ => D.weight_nonneg E i k)
    (Finset.mem_univ j))
  refine (E.nonneg i).lt_of_ne fun hzero => ?_
  rw [← hzero, mul_zero] at hp
  linarith

end UniqueCFT.Entropy.Kosaki
end
