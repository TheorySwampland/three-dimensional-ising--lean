module

public import UniqueCFT.Selection.ChartWardPositive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! An induced pairing for a surjective readout. The norm, positivity
and small-defect constants are uniform in the actual pairing and the
readout. Neither a preferred right inverse nor a square readout is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open scoped Matrix Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Invert the push of the inverse label pairing. -/
def induced (W : Matrix ι κ ℝ) (H : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  (push W H⁻¹)⁻¹

/-- The lower bound on the push of the inverse pairing. -/
def pushLower (μ R : ℝ) : ℝ := μ * (R⁻¹) ^ 2 * (R⁻¹) ^ 2

/-- A common upper bound on the readout, inverse label pairing and
induced center pairing. -/
def sizeBound (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μ R : ℝ) : ℝ :=
  max R (max (‖(1 : Matrix κ κ ℝ)‖ / μ) (‖(1 : Matrix ι ι ℝ)‖ / pushLower μ R))

/-- Quantitative surjectivity and positivity of the original labels. -/
structure LabelBounds (W : Matrix ι κ ℝ) (H : Matrix κ κ ℝ) (μ R : ℝ) : Prop where
  lower : 0 < μ
  upper : 0 < R
  symmetric : H.IsSymm
  positive : QuadraticLower H μ
  form_bound : ‖H‖ ≤ R
  readout : ‖W‖ ≤ R
  right : ∃ V : Matrix κ ι ℝ, W * V = 1 ∧ ‖V‖ ≤ R

namespace LabelBounds

variable {W W' : Matrix ι κ ℝ} {H H' : Matrix κ κ ℝ} {μ R : ℝ}
variable (h : LabelBounds W H μ R)

include h

theorem inverse_eq : H * H⁻¹ = 1 ∧ H⁻¹ * H = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det H).mp (h.positive.isUnit h.lower)
  exact ⟨H.mul_nonsing_inv hd, H.nonsing_inv_mul hd⟩

theorem push_lower_pos : 0 < pushLower μ R :=
  mul_pos (mul_pos h.lower (sq_pos_of_pos (inv_pos.mpr h.upper)))
    (sq_pos_of_pos (inv_pos.mpr h.upper))

theorem push_lower : QuadraticLower (push W H⁻¹) (pushLower μ R) := by
  obtain ⟨V, hv, hv'⟩ := h.right
  exact (h.positive.inverse h.lower.le h.inverse_eq.1 h.upper h.form_bound).push
    (mul_nonneg h.lower.le (sq_nonneg _)) hv h.upper hv'

theorem induced_eq : induced W H * push W H⁻¹ = 1 ∧ push W H⁻¹ * induced W H = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (h.push_lower.isUnit h.push_lower_pos)
  exact ⟨Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd⟩

theorem symmetric_induced : (induced W H).IsSymm :=
  inverse_symmetric (push_symmetric W (inverse_symmetric h.symmetric h.inverse_eq.1))
    h.induced_eq.2

theorem bounds :
    ‖W‖ ≤ sizeBound ι κ μ R ∧ ‖H⁻¹‖ ≤ sizeBound ι κ μ R ∧
      ‖induced W H‖ ≤ sizeBound ι κ μ R := by
  have hu := h.positive.inverse_bound h.lower h.inverse_eq.1
  have hk := h.push_lower.inverse_bound h.push_lower_pos h.induced_eq.2
  exact ⟨h.readout.trans (le_max_left _ _),
    hu.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hk.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem size_pos : 0 < sizeBound ι κ μ R := h.upper.trans_le (le_max_left _ _)

theorem push_bound_norm : ‖push W H⁻¹‖ ≤ sizeBound ι κ μ R ^ 3 := by
  have hL := h.size_pos
  obtain ⟨hw, hu, _⟩ := h.bounds
  have hle := triple_bound W H⁻¹ Wᵀ
  rw [Matrix.frobenius_norm_transpose] at hle
  refine hle.trans ?_
  rw [pow_succ, pow_two]
  gcongr

theorem positive_induced :
    QuadraticLower (induced W H) (pushLower μ R * ((sizeBound ι κ μ R ^ 3)⁻¹) ^ 2) :=
  h.push_lower.inverse h.push_lower_pos.le h.induced_eq.2 (pow_pos h.size_pos _) h.push_bound_norm

/-- Propagate a first-order error in the step and in the readout.
The same constant controls consecutive changes of the induced form. -/
theorem step (h' : LabelBounds W' H' μ R) (B : Matrix ι ι ℝ) (F : Matrix κ κ ℝ)
    {r : ℝ} (hstep : ‖H * F - Fᵀ * H‖ ≤ r) (hlabel : ‖B * W - W * F‖ ≤ r)
    (hw : ‖W' - W‖ ≤ r) (hh : ‖H' - H‖ ≤ r) :
    let L := sizeBound ι κ μ R
    ‖induced W H * B - Bᵀ * induced W H‖ ≤ (L ^ 6 + 2 * L ^ 4) * r ∧
    ‖induced W' H' - induced W H‖ ≤ (L ^ 6 + 2 * L ^ 4) * r := by
  let L := sizeBound ι κ μ R
  have hL : 0 < L := h.size_pos
  have hr := (norm_nonneg _).trans hstep
  obtain ⟨hW, hU, hK⟩ := h.bounds
  obtain ⟨hW', hU', hK'⟩ := h'.bounds
  constructor
  · have hpush := push_bound B W F h.inverse_eq.1 h.inverse_eq.2
    refine (dual_bound h.induced_eq.1 h.induced_eq.2 B).trans ?_
    calc
      _ ≤ L * (L * (L * r * L) * L + 2 * r * L * L) * L := by
        apply mul_le_mul _ hK (norm_nonneg _) (by positivity)
        apply mul_le_mul hK _ (norm_nonneg _) hL.le
        exact hpush.trans (by dsimp only [L]; gcongr)
      _ = _ := by dsimp only [L]; ring
  · have hpush := push_change W W' H⁻¹ H'⁻¹
    have hinv := inverse_change h.inverse_eq.1 h'.inverse_eq.2
    have hi : ‖H'⁻¹ - H⁻¹‖ ≤ L * r * L := hinv.trans (by dsimp only [L]; gcongr)
    refine (inverse_change h.induced_eq.2 h'.induced_eq.1).trans ?_
    calc
      _ ≤ L * (r * L * L + L * (L * r * L) * L + L * L * r) * L := by
        apply mul_le_mul _ hK (norm_nonneg _) (by positivity)
        apply mul_le_mul hK' _ (norm_nonneg _) hL.le
        exact hpush.trans (by dsimp only [L] at hi ⊢; gcongr)
      _ = _ := by dsimp only [L]; ring

end LabelBounds
end UniqueCFT.Selection.ChartWard
end
