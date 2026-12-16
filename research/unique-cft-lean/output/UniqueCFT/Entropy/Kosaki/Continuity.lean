module

public import UniqueCFT.Entropy.Kosaki.Integral
public import UniqueCFT.Entropy.Kosaki.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A dimension-free relative entropy comparison. The second density may
be a regularized product. Only the first density is varied in the trace
norm, understood as the dual norm of bounded real test matrices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix SSA
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ χ X : Matrix ι ι ℝ} {δ K a t T : ℝ}

theorem objective_le_of_close
    (hclose : ∀ Y : Matrix ι ι ℝ, |((ρ - σ) * Y).trace| ≤ δ * ‖Y‖)
    (ht : 0 < t) (χ X : Matrix ι ι ℝ) :
    objective ρ χ t X ≤ objective σ χ t X + δ * (2 * ‖X‖ + t * ‖X‖ ^ 2) := by
  have h₁ := (abs_le.mp (hclose X)).2
  have h₂ := (abs_le.mp (hclose (Xᵀ * X))).1
  rw [Matrix.sub_mul, trace_sub] at h₁
  rw [Matrix.sub_mul, trace_sub, ← conjTranspose_eq_transpose_of_trivial,
    l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial] at h₂
  unfold objective
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.le]

private theorem norm_error (hK : 0 ≤ K) (ht : 0 < t)
    (hx : ‖X‖ ≤ Real.sqrt K / (2 * Real.sqrt t)) :
    2 * ‖X‖ + t * ‖X‖ ^ 2 ≤ Real.sqrt K / Real.sqrt t + K / 4 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) ht.le)).trans ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt ht.le]
  have hs := (Real.sqrt_pos.mpr ht).ne'
  apply le_of_eq
  field_simp
  ring

/-- A bound on the optimal test for the original density suffices for an
upper comparison, even if the perturbed optimum is not known to be bounded. -/
theorem value_le_of_close (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hχ : χ.PosSemidef)
    (hs : σ.trace = 1) (hK : 0 ≤ K) (hdom : ρ ≤ K • χ)
    (ha : 0 < a) (hlo : a • σ ≤ χ) (hδ : 0 ≤ δ)
    (hclose : ∀ X : Matrix ι ι ℝ, |((ρ - σ) * X).trace| ≤ δ * ‖X‖)
    (ht : 0 < t) :
    value ρ χ t ≤ 1 / (a + t) + δ * (Real.sqrt K / Real.sqrt t + K / 4) := by
  obtain ⟨X, _, he, hx⟩ := exists_bounded_optimizer hρ hχ hK hdom ht
  rw [← he]
  exact (objective_le_of_close hclose ht χ X).trans
    (add_le_add ((objective_le_value hσ hχ ht X).trans (value_le_of_lower hσ hs ha.le hlo ht))
      (mul_le_mul_of_nonneg_left (norm_error hK ht hx) hδ))

/-- A cutoff separates the error from changing the first density and the
uniform inverse-square tail. The bound is independent of the matrix size. -/
theorem relativeEntropy_le_of_close
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hχ : χ.PosSemidef)
    (hr : ρ.trace = 1) (hs : σ.trace = 1) (hK : 0 ≤ K) (hdom : ρ ≤ K • χ)
    (ha : 0 < a) (ha' : a ≤ 1) (hlo : a • σ ≤ χ) (hδ : 0 ≤ δ)
    (hclose : ∀ X : Matrix ι ι ℝ, |((ρ - σ) * X).trace| ≤ δ * ‖X‖)
    (hT : 0 < T) : relativeEntropy ρ χ ≤
      -Real.log a + δ * (2 * Real.sqrt (K * T) + K * T / 4) + 1 / T := by
  let D := Resolution.spectral hρ
  let E := Resolution.spectral hχ
  apply integral_le_of_cutoff (integrableOn D E hr (weight_support D E hdom))
    ha ha' hδ hK hT
  · intro t ht
    linarith only [value_le_of_close hρ hσ hχ hs hK hdom ha hlo hδ hclose ht]
  · intro t ht
    exact sub_le_sub (value_le hρ hχ hr ht) le_rfl

end UniqueCFT.Entropy.Kosaki
end
