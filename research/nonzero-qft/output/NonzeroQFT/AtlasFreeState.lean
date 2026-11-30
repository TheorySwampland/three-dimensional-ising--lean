module

public import NonzeroQFT.AtlasBoxFree
public import NonzeroQFT.AtlasFreeLimit

/-! The complete Atlas free law agrees with the project's law by weak convergence.
The pinned Atlas free state is defined by a weak subsequence of the same cubes. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- An Atlas free-state weak subsequence identifies the same probability law as the
project's full free-box limit, with no restrictions on the observable. -/
theorem IsFreeBoundaryState.atlasFreeState_eq {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν) :
    StatMech.Ising.freeState 3 β 0 = ν := by
  obtain ⟨φ, hφ, hweak⟩ := StatMech.Ising.freeState_isInfiniteVolumeState 3 β 0
  have heq : (fun r => StatMech.Ising.freeMeasure 3 r β 0) = freeBoxLaw β :=
    funext fun r => Subtype.ext (freeBoxLaw_eq_atlas β r).symm
  apply hν.eq_of_subseq_freeBoxLaw hφ
  simpa only [← heq, StatMech.WeakConvergesTo] using hweak

/-- The centered-box supremum agrees with the spin product integrated against the
Atlas free state, using the same spin signs at every site. -/
theorem freeSpinProductMoment_eq_atlas_integral {β : ℝ} (hβ : 0 ≤ β) (A : Finset Site) :
    freeSpinProductMoment β A =
      ∫ σ, (∏ x ∈ A, StatMech.Ising.spin σ x) ∂(StatMech.Ising.freeState 3 β 0).toMeasure := by
  obtain ⟨ν, hν⟩ := exists_freeBoundaryState_of_nonneg hβ
  rw [hν.freeSpinProductMoment_eq_integral hβ A, hν.atlasFreeState_eq]
  simp only [StatMech.Ising.spin, spinValue]

/-- The pair integral keeps the origin value one because the two spin factors
remain present when the two sites coincide. -/
theorem freeSpinCorrelation_eq_atlas_integral {β : ℝ} (hβ : 0 ≤ β) (x : Site) :
    freeSpinCorrelation β x =
      ∫ σ, StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ x ∂
        (StatMech.Ising.freeState 3 β 0).toMeasure := by
  obtain ⟨ν, hν⟩ := exists_freeBoundaryState_of_nonneg hβ
  rw [hν.freeSpinCorrelation_eq hβ x, hν.atlasFreeState_eq]
  simp only [StatMech.Ising.spin, spinValue]

/-- The native susceptibility is the unaveraged sum of the Atlas pair integrals
over precisely the Atlas centered cube. -/
theorem boxSusceptibility_eq_atlas_integral (ν : CriticalState) (r : ℕ) :
    boxSusceptibility ν r = ∑ x ∈ StatMech.Ising.boxFinset 3 r,
      ∫ σ, StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ x ∂
        (StatMech.Ising.freeState 3 criticalBeta 0).toMeasure := by
  rw [← freeBoxSusceptibility_critical_eq ν r, atlasBoxFinset_eq]
  unfold freeBoxSusceptibility
  exact Finset.sum_congr rfl fun x _ => freeSpinCorrelation_eq_atlas_integral criticalBeta_nonneg x

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
