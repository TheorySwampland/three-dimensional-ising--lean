module

public import PositiveFourth.Spin
public import NonzeroQFT.SelectionGibbs

/-! The unscaled four-spin deficit, including coincident labels. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Minus the joint fourth cumulant of the four labelled spins. -/
def spinDeficit (ν : CriticalState) (z : Fin 4 → Site) : ℝ :=
  let C (i j : Fin 4) := spinCorrelation ν (z j - z i)
  C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2 -
    ∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure

theorem spinDeficit_nonneg (ν : CriticalState) (z : Fin 4 → Site) :
    0 ≤ spinDeficit ν z := by
  apply sub_nonneg.mpr
  simpa only [ν.correlate] using ν.spin_four_le z

/-- Every pairing and the four-spin term pick up the same fourth power. -/
theorem cutoffFourthDeficit_eq (ν : CriticalState) (p : NormalizationProbe) (a : ℝ)
    (z : Fin 4 → Site) :
    cutoffFourthDeficit ν p a z =
      ((normalization ν p a)⁻¹ * a ^ 3) ^ 4 * spinDeficit ν z := by
  simp only [cutoffFourthDeficit, cutoffSpinCorrelation, Fin.prod_univ_two',
    ν.correlate, spinDeficit]
  ring

/-- The bound used for a window where all four two-point functions lie
between the same pair of constants. The window need not contain any label. -/
def HasLatticeBubble (ν : CriticalState) : Prop :=
  ∀ (z : Fin 4 → Site) (S : Finset Site) (l u : ℝ), 0 ≤ l → 0 ≤ u →
    (∀ i, ∀ x ∈ S, l ≤ spinCorrelation ν (x - z i)) →
    (∀ i, ∀ x ∈ S, spinCorrelation ν (x - z i) ≤ u) →
    ((S.card : ℝ) * l ^ 4) ^ 2 ≤ 9 * spinDeficit ν z * u ^ 4 *
      (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x) ^ 2)

end IsingI
end
