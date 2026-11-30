module

public import NonzeroQFT.HankelSpectrumMeasure

/-! Spectral representation for bounded positive Hankel sequences. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- A bounded sequence whose shifted Hankel forms are positive is the moment sequence
of a positive finite measure on `[0, 1]`. The zeroth moment gives the total mass. -/
theorem HankelPositive.exists_hausdorff_measure {a : ℕ → ℝ} (ha : HankelPositive a)
    (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) :
    ∃ μ : FiniteMeasure (Set.Icc (0 : ℝ) 1), ∀ k : ℕ,
      (∫ t, (t : ℝ) ^ k ∂μ.toMeasure) = a k :=
  exists_hausdorff_moments a (ha.completeMonotone hb)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
