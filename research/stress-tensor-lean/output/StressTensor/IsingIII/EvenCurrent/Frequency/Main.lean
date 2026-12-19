module

public import StressTensor.IsingIII.EvenCurrent.Frequency.Product
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Positive extremal angular mode of a tensor power of a plane
rotation. The input basis vector contributes the polarization and the
output coordinate contributes its complex conjugate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open StressTensor.Separation
open UniqueCFT.Radial
open StressTensor.IsingIII.RadialSpin.Odd

private theorem axis_character (v w : Fin 3) :
    ∃ b c : ℂ, ∀ t : ℝ, (planeTurn 0 1 (t / 2) (axis v) w : ℂ) =
      1 / 2 * (![1, Complex.I, 0] : Fin 3 → ℂ) v *
        (![1, -Complex.I, 0] : Fin 3 → ℂ) w * wave 1 t + b * wave (-1) t + c := by
  refine ⟨1 / 2 * (![1, -Complex.I, 0] : Fin 3 → ℂ) v *
    (![1, Complex.I, 0] : Fin 3 → ℂ) w, if v = 2 ∧ w = 2 then 1 else 0, ?_⟩
  intro t
  have hi : (0 : Fin 3) ≠ 1 := by decide
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  have h₃ : (2 : Fin 3) ≠ 1 := by decide
  simp only [wave, Int.cast_one, Int.cast_neg, neg_one_mul, one_mul, Complex.exp_mul_I,
    Complex.sin_neg, Complex.cos_neg]
  fin_cases v <;> fin_cases w <;>
    simp [planeTurn_i hi, planeTurn_j hi, planeTurn_other h₂ h₃, axis,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- The positive frequency of order `m` in an `m`-fold rotation factors
as the product of the two circular polarizations. -/
theorem extract_axes {m : ℕ} (v w : Rank.Index m) :
    Separation.extract (m : ℤ) (fun t =>
      ∏ i, (planeTurn 0 1 (t / 2) (axis (v i)) (w i) : ℂ)) =
      (1 / 2 : ℂ) ^ m * (∏ i, (![1, Complex.I, 0] : Fin 3 → ℂ) (v i)) *
        (∏ i, (![1, -Complex.I, 0] : Fin 3 → ℂ) (w i)) := by
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_const] using
      extract_top_product (fun i t => (planeTurn 0 1 (t / 2) (axis (v i)) (w i) : ℂ))
        (fun i => (1 / 2 : ℂ) * (![1, Complex.I, 0] : Fin 3 → ℂ) (v i) *
          (![1, -Complex.I, 0] : Fin 3 → ℂ) (w i))
        (fun i => axis_character (v i) (w i)) Finset.univ

end StressTensor.IsingIII.EvenCurrent
end
