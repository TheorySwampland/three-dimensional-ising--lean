import NonzeroQFT.AtlasFreeState
import NonzeroQFT.SelectionMMS
import Code.FrontierA.IsingCriticalPowerBounds

/-!
The Atlas free-state moment bridge targets Deicyde/atlas-lean at
`035e1808ca0c8983682b74153a02628d616d77ce`. The free state is identified using
the full weak law in `AtlasFreeState`. The `Code` import is from the Atlas
statistical mechanics source root.
-/

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology
open StatMech

/-- Atlas and the native centered cubes give the same infinite-volume free spin
product. Eventual agreement only needs cubes containing the product support. -/
theorem freeSpinProductMoment_eq_atlas {β : ℝ} (hβ : 0 ≤ β) (A : Finset Site) :
    freeSpinProductMoment β A =
      ∫ ω, StatMech.Ising.spinProd A ω ∂(StatMech.Ising.freeState 3 β 0).toMeasure := by
  simpa only [StatMech.Ising.spinProd] using freeSpinProductMoment_eq_atlas_integral hβ A

/-- The normalized Atlas pair kernel uses one at zero displacement, where the
two equal spins give a square and the singleton-set spin product differs. -/
theorem freeSpinCorrelation_eq_atlas {β : ℝ} (hβ : 0 ≤ β) (x : Site) :
    freeSpinCorrelation β x = StatMech.FrontierA.currentContinuityFreePairKernel 3 β x := by
  by_cases hx : x = 0
  · simp [freeSpinCorrelation, StatMech.FrontierA.currentContinuityFreePairKernel, hx]
  · rw [freeSpinCorrelation, ite_eq_right hx, StatMech.FrontierA.currentContinuityFreePairKernel,
      ite_eq_right hx, freeSpinProductMoment_eq_atlas hβ]
    simp only [StatMech.FrontierB.currentContinuityFreeTwoPoint, StatMech.Percolation.origin]

/-- Sum the Atlas kernel over the project's exact centered cube, with the origin
contribution included and no averaging factor. -/
theorem boxSusceptibility_eq_atlas (ν : CriticalState) (r : ℕ) :
    boxSusceptibility ν r =
      ∑ x ∈ StatMech.Ising.boxFinset 3 r,
        StatMech.FrontierA.currentContinuityFreePairKernel 3 criticalBeta x := by
  rw [← freeBoxSusceptibility_critical_eq ν r, atlasBoxFinset_eq]
  unfold freeBoxSusceptibility
  exact Finset.sum_congr rfl fun x _ => freeSpinCorrelation_eq_atlas criticalBeta_nonneg x

/-- In three dimensions the Atlas exponents are two below and one above,
with the sup radius in both cases. The temperature identification is separate. -/
theorem criticalSpinCorrelation_powerBounds_of_atlas (ν : CriticalState)
    (hβ : criticalBeta = IsingFK.betaC (Ising.magnetization 3)) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ x : Site, x ≠ 0 →
      c / (latticeRadius x : ℝ) ^ 2 ≤ spinCorrelation ν x ∧
        spinCorrelation ν x ≤ C / (latticeRadius x : ℝ) := by
  obtain ⟨c, C, hc, hcC, hpower⟩ :=
    StatMech.FrontierA.criticalIsingTwoPoint_powerBounds (d := 3) (by decide)
  refine ⟨c, C, hc, hcC, fun x hx => ?_⟩
  have hG : StatMech.FrontierB.currentContinuityFreeTwoPoint 3 criticalBeta
      (StatMech.Percolation.origin 3) x = spinCorrelation ν x := by
    rw [← freeSpinCorrelation_critical_eq ν x, freeSpinCorrelation_eq_atlas criticalBeta_nonneg,
      StatMech.FrontierA.currentContinuityFreePairKernel, ite_eq_right hx]
  have hp := hpower (StatMech.Percolation.origin 3) x
    (by simpa [StatMech.Percolation.origin] using hx.symm)
  rw [← hβ, hG] at hp
  simpa [StatMech.FrontierA.criticalIsingSupRadius, latticeRadius, StatMech.Percolation.origin] using hp

end ConstructiveQFT.Model.Ising3D.ScalingLimit
