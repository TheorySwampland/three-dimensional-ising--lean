module

public import NonzeroQFT.FreeObservable
public import NonzeroQFT.SelectionSpinCovariance
import NonzeroQFT.SelectionAssociationFinite
import NonzeroQFT.GriffithsBox

/-! Positive association on finite spin observables of the infinite free state. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

private def restrictBoxObservable (r : ℕ) (S : Finset Site)
    (F : (↥S → Bool) → ℝ) (σ : BoxConfig r) : ℝ :=
  if h : S ⊆ box r then F (fun i => σ ⟨i.val, h i.property⟩) else 0

private theorem monotone_restrictBoxObservable (r : ℕ) {S : Finset Site}
    {F : (↥S → Bool) → ℝ} (hF : Monotone F) :
    Monotone (restrictBoxObservable r S F) := by
  intro σ τ hστ
  by_cases hs : S ⊆ box r
  · simp only [restrictBoxObservable, dite_eq_left hs]
    exact hF fun i => hστ ⟨i.val, hs i.property⟩
  · simp only [restrictBoxObservable, dite_eq_right hs, le_refl]

private theorem restrictBoxObservable_mul (r : ℕ) {S : Finset Site}
    (F G : (↥S → Bool) → ℝ) :
    restrictBoxObservable r S (fun p => F p * G p) =
      fun σ => restrictBoxObservable r S F σ * restrictBoxObservable r S G σ := by
  funext σ
  by_cases hs : S ⊆ box r <;> simp [restrictBoxObservable, hs]

/-- Positive association in the boxes passes to every real increasing cylinder
observable of the thermodynamic free state. -/
theorem IsFreeBoundaryState.spinPositiveAssociation {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (hβ : 0 ≤ β) :
    SpinPositiveAssociation ν := by
  intro S F G hF hG
  have hlim (J : (↥S → Bool) → ℝ) :
      Tendsto (fun r => boxExpectation r β .free (restrictBoxObservable r S J)) atTop
        (𝓝 (∫ σ, J (fun i => σ i.val) ∂ν.toMeasure)) :=
    hν.tendsto_boxObservable S J
  unfold cylinderCovariance spinCovariance
  apply sub_nonneg.mpr
  refine le_of_tendsto_of_tendsto ((hlim F).mul (hlim G)) (hlim (fun p => F p * G p)) ?_
  apply Eventually.of_forall
  intro r
  change boxExpectation r β .free (restrictBoxObservable r S F) *
    boxExpectation r β .free (restrictBoxObservable r S G) ≤
      boxExpectation r β .free (restrictBoxObservable r S (fun p => F p * G p))
  rw [restrictBoxObservable_mul]
  exact boxExpectation_mul_le_of_monotone hβ (monotone_restrictBoxObservable r hF)
    (monotone_restrictBoxObservable r hG)

/-- The critical free state has nonnegative covariance for increasing cylinder observables. -/
theorem CriticalState.spinPositiveAssociation (ν : CriticalState) :
    SpinPositiveAssociation ν.val :=
  ν.property.spinPositiveAssociation criticalBeta_nonneg

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
