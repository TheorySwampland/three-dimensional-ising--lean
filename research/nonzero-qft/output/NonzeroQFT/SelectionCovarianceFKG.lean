module

public import NonzeroQFT.FreeSpin
public import NonzeroQFT.SelectionCubeOrder
public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.SelectionMoment
public import NonzeroQFT.SelectionSpinCovariance
public import NonzeroQFT.SpinCylinder

/-! Bounds on finite spin observables from their coordinate oscillations and positive association. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory
open scoped BigOperators

private theorem integral_weightedPatternSpin (ν : CriticalState) {S : Finset Site}
    (U : ↥S → ℝ) :
    (∫ σ, weightedPatternSpin U (fun i => σ i.val) ∂ν.val.toMeasure) = 0 := by
  change (∫ σ, ∑ i : ↥S, U i * spinValue σ i.val ∂ν.val.toMeasure) = 0
  rw [integral_finsetSum]
  · simp [integral_const_mul, ν.integral_spinValue]
  · intro i _
    exact integrable_spinCylinderObservable ν.val S
      (fun p => U i * (if p i then 1 else -1))

/-- Stationarity and centering express the covariance of two weighted spin sums through
the two-point function. -/
theorem CriticalState.covariance_weightedPatternSpin (ν : CriticalState) {S : Finset Site}
    (U V : ↥S → ℝ) :
    cylinderCovariance ν.val (weightedPatternSpin U) (weightedPatternSpin V) =
      ∑ i : ↥S, ∑ j : ↥S, U i * V j * spinCorrelation ν (j.val - i.val) := by
  classical
  unfold cylinderCovariance spinCovariance
  rw [integral_weightedPatternSpin, zero_mul, sub_zero]
  let w (x : Site) : ℝ := if h : x ∈ S then U ⟨x, h⟩ else 0
  let u (x : Site) : ℝ := if h : x ∈ S then V ⟨x, h⟩ else 0
  have hw (i : ↥S) : w i.val = U i := by simp [w, i.property]
  have hu (i : ↥S) : u i.val = V i := by simp [u, i.property]
  simpa only [weightedPatternSpin, ← Finset.sum_coe_sort S, add_zero, hw, hu, spinValue] using
    integral_finset_spin_mul ν.val S S w u 0 0 (spinCorrelation ν) ν.correlate

/-- Positive association bounds the absolute covariance of two finite spin observables by
the spin two-point function weighted by their coordinate oscillations. -/
theorem CriticalState.abs_covariance_le_oscillations (ν : CriticalState)
    (hFKG : SpinPositiveAssociation ν.val) (S : Finset Site)
    (F H : (↥S → Bool) → ℝ) (U V : ↥S → ℝ)
    (hF : ∀ p i, |F (Function.update p i true) - F (Function.update p i false)| ≤ 2 * U i)
    (hH : ∀ p i, |H (Function.update p i true) - H (Function.update p i false)| ≤ 2 * V i) :
    |cylinderCovariance ν.val F H| ≤
      ∑ i : ↥S, ∑ j : ↥S, U i * V j * spinCorrelation ν (j.val - i.val) := by
  obtain ⟨hFplus, hFminus⟩ := monotone_weightedPatternSpin_add_sub U F hF
  obtain ⟨hHplus, hHminus⟩ := monotone_weightedPatternSpin_add_sub V H hH
  have hpp := hFKG S _ _ hFplus hHplus
  have hpm := hFKG S _ _ hFplus hHminus
  have hmp := hFKG S _ _ hFminus hHplus
  have hmm := hFKG S _ _ hFminus hHminus
  simp only [cylinderCovariance_add_left, cylinderCovariance_sub_left,
    cylinderCovariance_add_right, cylinderCovariance_sub_right] at hpp hpm hmp hmm
  rw [← ν.covariance_weightedPatternSpin U V, abs_le]
  exact ⟨by linarith only [hpp, hmm], by linarith only [hpm, hmp]⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
