module

public import NonzeroQFT.ContactWick
public import Mathlib.Analysis.Real.Sqrt

/-! Compact contact exclusion on square-root susceptibility record scales. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter NonzeroQFT

/-- Square-root control of a susceptibility ratio gives the same rate for the
covariance mass in field units. -/
theorem CriticalState.exists_record_covariance_mass_bound_sqrt (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ m : ℕ, 0 < m → m ≤ N →
      boxSusceptibility ν m / boxSusceptibility ν N ≤ Real.sqrt ((m : ℝ) / N) →
      ((N : ℝ)⁻¹)^3 * ((normalization ν selectionProbe (N : ℝ)⁻¹)^2)⁻¹ *
        boxSusceptibility ν m ≤ C * Real.sqrt ((m : ℝ) / N) := by
  obtain ⟨C, hC, hb⟩ := ν.exists_covariance_mass_bound_of_ratio_le
  exact ⟨C, hC, fun N hN m _ _ hrec => hb N hN m _ hrec⟩

/-- Square-root susceptibility records suffice to exclude every collision
diagonal, uniformly on compact sets in each fixed arity. -/
theorem HasFreeBoxWickBound.compactContactExclusion_sqrt (hw : HasFreeBoxWickBound criticalBeta)
    (ν : CriticalState) (N : ℕ → ℕ) (hNpos : ∀ j, 0 < N j) (hNtop : Tendsto N atTop atTop)
    (hrecord : ∀ j r : ℕ, 0 < r → r ≤ N j →
      boxSusceptibility ν r / boxSusceptibility ν (N j) ≤ Real.sqrt ((r : ℝ) / (N j)))
    (n R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ A : Finset (Fin n → Site),
      (∀ z ∈ A, (∀ i, ‖latticePoint (N j : ℝ)⁻¹ (z i)‖ ≤ (R : ℝ)) ∧
        ∃ i l, i ≠ l ∧ dist (latticePoint (N j : ℝ)⁻¹ (z i))
          (latticePoint (N j : ℝ)⁻¹ (z l)) ≤ δ) →
      (∑ z ∈ A, ‖cutoffSpinCorrelation ν.val selectionProbe (N j : ℝ)⁻¹ z‖) < ε :=
  hw.compactContactExclusion_of_rate ν N hNpos hNtop Real.sqrt Real.sqrt_monotone
    Real.sqrt_zero Real.continuous_sqrt.continuousAt hrecord n R hε

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
