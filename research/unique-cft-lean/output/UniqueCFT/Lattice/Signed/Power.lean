module

public import UniqueCFT.Lattice.Signed.Submultiplicative
public import UniqueCFT.Lattice.Signed.Small
public import UniqueCFT.Analysis.MinorDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single fixed-aspect-ratio estimate with coefficient one gives
a positive power for the normalized signed determinant. No rate in
the small-prefactor statement is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState}

/-- The susceptibility densities telescope across the separating
record, while the factor one half in the second exterior power remains. -/
theorem signedDeterminant_of_unit {b : ℕ} (hb : 2 ≤ b)
    (h : ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      SignedDeterminantAt ν o r R (density ν R / density ν r)) :
    SignedDeterminant ν := by
  let P (r R : ℕ) (K : ℝ) := ∀ o : Site,
    SignedDeterminantAt ν o r R (K * (density ν R / density ν r))
  have hb0 : 0 < b := by omega
  have hbase {r R : ℕ} (hr : 0 < r) (hR : b * r ≤ R) : P r R 1 := by
    intro o
    rw [one_mul]
    exact h o r R hr hR
  have hmono {r R : ℕ} (hr : 0 < r) (hR : b * r ≤ R) {K : ℝ} (hk : 1 ≤ K)
      (h₁ : P r R 1) : P r R K := by
    intro o
    exact (h₁ o).mono (mul_le_mul_of_nonneg_right hk
      (div_nonneg (density_pos ν ((Nat.mul_pos hb0 hr).trans_le hR)).le (density_pos ν hr).le))
  have hstep {r R : ℕ} (hr : 0 < r) (hR : b * (b * r) ≤ R) {K : ℝ}
      (hk : P (b * r) R K) : P r R (K / 2) := by
    intro o
    have hbr := Nat.mul_pos hb0 hr
    have hbr' : 0 < density ν (b * r) := density_pos ν hbr
    have hg : r < b * r := lt_mul_of_one_lt_left hr (by omega)
    have hl : b * r ≤ R := (Nat.le_mul_of_pos_left _ hb0).trans hR
    apply ((h o r _ hr le_rfl).compose (hk o) hg hl
      (div_nonneg hbr'.le (density_pos ν hr).le)).mono
    apply le_of_eq
    rw [mul_left_comm (density ν (b*r) / density ν r) K,
      div_mul_div_comm, mul_comm (density ν r), mul_div_mul_left _ _ hbr'.ne']
    ring
  obtain ⟨ζ, hζ, hpow⟩ := minor_decay (P := P) hb hmono hbase hstep
  exact ⟨b, 4, ζ, hb, by norm_num, hζ, fun o _ _ hr hR => hpow hr hR o⟩

theorem SignedDeterminantSmall.power (h : SignedDeterminantSmall ν) :
    SignedDeterminant ν := by
  obtain ⟨b, hb, h⟩ := h 1 one_pos
  apply signedDeterminant_of_unit hb
  intro o r R hr hR
  simpa only [one_mul, SignedDeterminantAt] using h o r R hr hR

end UniqueCFT.Mixing
end
