module

public import UniqueCFT.Lattice.ExternalField.BandPower
public import UniqueCFT.Lattice.ExternalField.MiddleSurface
import Mathlib.Tactic.Positivity

/-!
# The middle of a band

Use equally spaced surfaces in a fixed central subinterval. The local
window size and the upper dose threshold are selected before the lower
dose, so the two dose conditions can be imposed in that order.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit (density)
open Erasure Observation MeasureTheory

theorem exists_middle_band_power (ν : CriticalState) (k : ℕ) (hk : 0 < k)
    {L p : ℝ} (hL : 2 ≤ L) (hp : 1 < p) :
    ∃ (a b : ℕ) (τ : ℝ), 1 ≤ b ∧ b < a ∧ 0 < τ ∧
    ∀ δ A : ℝ, 0 < δ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Finset Site) (o : Site) (μ : Measure (↥D → ℝ)) [IsFiniteMeasure μ]
      (r R d s K : ℕ) (α : ℝ),
      0 < s → a * s ≤ d → r + 4 * d ≤ R → R ≤ k * d → R ≤ K * s → K * s ≤ 2 * R →
      translate o (box R) ⊆ D →
      (∀ t, r + 2 * d ≤ t → t ≤ r + 3 * d → ∀ m ∈ surface D o t,
        Gibbs.LocalReport ν D μ (surface D o r) m (b * s) L τ p) →
      BulkReport ν D μ o r R d s δ →
      Real.sqrt (density ν R / density ν s) ≤ A * (K : ℝ) ^ (-α) →
      (∫ g, bandCost D o r R g ∂μ) ≤
        C * (K : ℝ) ^ (1 / 2 - α + 3 * (1 - rate p ^ 4) / 2) := by
  obtain ⟨a, b, τ, _, hb, hτ, h⟩ := exists_band_power ν k hk hL hp
  let a' := max a (2 * b + 1)
  have hba' : 2 * b < a' := Nat.lt_of_succ_le (le_max_right _ _)
  have hba : b < a' := by omega
  refine ⟨a', b, τ, hb, hba, hτ, ?_⟩
  intro δ A hδ hA
  obtain ⟨C, hC, he⟩ := h (1 / (8 * (k : ℝ))) δ A (by positivity) hδ hA
  refine ⟨C, hC, ?_⟩
  intro D o μ _ r R d s K α hs hd hr hR hK hK' hD htest hbulk hratio
  have hsmall := (Nat.mul_lt_mul_of_pos_right hba hs).trans_le hd
  have hdouble := (Nat.mul_lt_mul_of_pos_right hba' hs).trans_le hd
  rw [Nat.mul_assoc] at hdouble
  have hsd := (Nat.le_mul_of_pos_left s hb).trans hsmall.le
  obtain ⟨I, hcount, hsize, hi, ho, hgap⟩ := exists_middle_surfaces hk hs hsd hr hR hK hK'
  refine he D o μ r R d s K I α hs ((Nat.mul_le_mul_right s (le_max_left a (2 * b + 1))).trans hd)
    (by omega) hR hK hD hcount hsize ?_ ?_ hgap ?_ hbulk hratio
  · intro t ht
    have := hi t ht
    omega
  · intro t ht
    have := ho t ht
    omega
  · intro t ht
    have := ho t ht
    exact htest t (hi t ht) (by omega)

end UniqueCFT.Mixing
end
