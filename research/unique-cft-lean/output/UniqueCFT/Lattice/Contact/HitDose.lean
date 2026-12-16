module

public import UniqueCFT.Lattice.Overlap.Window
public import IsingI.BoxHit.Definition
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-! Select the local length after fixing the buffer and the small-dose
threshold. The upper bounds for the two arrays and the lower bound on
the actual reporting sites use the same integer subdivision factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Overlap IsingI.BoxHit

variable {b n s Q : ℕ} {p τ c A A' ℓ : ℝ}

/-- Converting the lower dose only costs a volume factor, since the
axial correlation is nonincreasing. -/
theorem varianceScale_le_report (ν : CriticalState) (hs : 0 < s)
    (h₁ : (s : ℝ) ≤ ℓ) (h₂ : ℓ ≤ 2 * (n : ℝ) * s) :
    varianceScale ν ℓ ≤ 27 * (2 * (n : ℝ))^3 * ((s : ℝ)^3 * density ν s) := by
  have hs' := Nat.cast_pos (α := ℝ) |>.mpr hs
  have hq : axialCorrelation ν s ≤ 27 * density ν s := by
    rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact ν.selectionMMS.axial_cube_le s hs
  have hl := hs'.trans_le h₁
  have hu := (ν.axial_antitone (Nat.le_floor h₁)).trans hq
  exact (mul_le_mul (pow_le_pow_left₀ hl.le h₂ 3) hu (axial_pos ν ℓ).le
    (by positivity)).trans_eq (by ring)

/-- Choose a uniform subdivision for the finite-volume dose estimates.
The coefficient on the original grid is amplified by the overlap moment
order. Only the lower bound on the reporting set is used for the bulk. -/
theorem exists_report_dose_ge (ν : CriticalState) (n₀ : ℕ) (hb : 1 ≤ b) (hp : 1 < p)
    (hτ : 0 < τ) (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') (hQ : 1 ≤ Q) :
    ∃ (n : ℕ) (δ : ℝ), 1 ≤ n ∧ n₀ ≤ n ∧ 0 < δ ∧
      (∀ (s : ℕ) (ℓ w : ℝ), 0 < s → (n : ℝ) * s ≤ ℓ → ℓ ≤ 2 * (n : ℝ) * s → 0 ≤ w →
        (varianceScale ν ℓ * w ≤ A → 2 * p * w ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ)) ∧
        (c ≤ varianceScale ν ℓ * w → δ ≤ (s : ℝ)^3 * density ν s * w)) ∧
      (∀ ℓ' w : ℝ, (n : ℝ) ≤ ℓ' → varianceScale ν ℓ' * w ≤ A' →
        w ≤ τ / varianceScale ν ((Q : ℝ) * (ℓ' / n))) := by
  have hp' : 0 < p := zero_lt_one.trans hp
  obtain ⟨θ, hθ, hm⟩ := small_relative_weight ν (show 0 < 2 * p * A by positivity) hτ
  obtain ⟨φ, hφ, hi⟩ := small_relative_weight ν hA' hτ
  obtain ⟨n, hn₀'⟩ := exists_nat_ge (max (n₀ : ℝ)
    (max 1 (max ((b : ℝ) / θ) ((Q : ℝ) / φ))))
  have hn := (le_max_right _ _).trans hn₀'
  have hlarge : n₀ ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn₀')
  have hn' : 1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hm' := (div_le_iff₀ hθ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hi' := (div_le_iff₀ hφ).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  refine ⟨n, c / (27 * (2 * (n : ℝ))^3), by exact_mod_cast hn', hlarge, by positivity, ?_, ?_⟩
  · intro s ℓ w hs h₁ h₂ hw
    have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    have hsl := (le_mul_of_one_le_left hs'.le hn').trans h₁
    have hpos := varianceScale_pos ν (hs'.trans_le hsl)
    constructor
    · intro h
      have hsmall : ((b * s : ℕ) : ℝ) ≤ θ * ℓ := by
        rw [Nat.cast_mul]
        refine (mul_le_mul_of_nonneg_right hm' hs'.le).trans ?_
        rw [mul_comm (n : ℝ) θ, mul_assoc]
        exact mul_le_mul_of_nonneg_left h₁ hθ.le
      refine le_trans ?_ (hm _ _ (by exact_mod_cast Nat.mul_pos hb hs) hsmall)
      rw [le_div_iff₀ hpos, mul_assoc, mul_comm w]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · intro h
      rw [div_le_iff₀' (by positivity)]
      refine h.trans ((mul_le_mul_of_nonneg_right
        (varianceScale_le_report ν hs hsl h₂) hw).trans_eq ?_)
      ring
  · intro ℓ' w hℓ h
    have hpos := hn₀.trans_le hℓ
    have ht : 1 ≤ ℓ' / n := (one_le_div hn₀).mpr hℓ
    have ht' : 1 ≤ (Q : ℝ) * (ℓ' / n) := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hQ) ht
    refine le_trans ?_ (hi _ ℓ' ht' ?_)
    · rw [le_div_iff₀' (varianceScale_pos ν hpos)]
      exact h
    · rw [← mul_div_assoc, div_le_iff₀ hn₀]
      exact (mul_le_mul_of_nonneg_right hi' hpos.le).trans_eq (by ring)

/-- The choice with no additional lower bound on the subdivision factor. -/
theorem exists_report_dose (ν : CriticalState) (hb : 1 ≤ b) (hp : 1 < p)
    (hτ : 0 < τ) (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') (hQ : 1 ≤ Q) :
    ∃ (n : ℕ) (δ : ℝ), 1 ≤ n ∧ 0 < δ ∧
      (∀ (s : ℕ) (ℓ w : ℝ), 0 < s → (n : ℝ) * s ≤ ℓ → ℓ ≤ 2 * (n : ℝ) * s → 0 ≤ w →
        (varianceScale ν ℓ * w ≤ A → 2 * p * w ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ)) ∧
        (c ≤ varianceScale ν ℓ * w → δ ≤ (s : ℝ)^3 * density ν s * w)) ∧
      (∀ ℓ' w : ℝ, (n : ℝ) ≤ ℓ' → varianceScale ν ℓ' * w ≤ A' →
        w ≤ τ / varianceScale ν ((Q : ℝ) * (ℓ' / n))) := by
  obtain ⟨n, δ, hn, _, hδ, hm, hi⟩ :=
    exists_report_dose_ge ν 1 hb hp hτ hc hA hA' hQ
  exact ⟨n, δ, hn, hδ, hm, hi⟩

end UniqueCFT.Mixing
end
