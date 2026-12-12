module

public import NonzeroQFT.OSGrowth
import NonzeroQFT.CurrentStep
import NonzeroQFT.FreeTupleMoment

/-! The labelled Lebowitz inequality. The sites are not assumed distinct. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped Topology

/-- In the one-pair recurrence with anchor 0 the three possible partners
give precisely the three pairings. Only labels, never sites, are erased. -/
private theorem freeBox_four_le (r : ℕ) (z : Fin 4 → Site) (hz : ∀ i, z i ∈ box r) :
    let E (x y : Site) := boxExpectation r criticalBeta .free
      fun σ => localSpin .free σ x * localSpin .free σ y
    boxExpectation r criticalBeta .free (fun σ => ∏ i, localSpin .free σ (z i)) ≤
      E (z 0) (z 1) * E (z 2) (z 3) + E (z 0) (z 2) * E (z 1) (z 3) +
        E (z 0) (z 3) * E (z 1) (z 2) := by
  have h := boxExpectation_le_sum_pair criticalBeta_nonneg r z hz 0
  have h0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have h1 : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have h2 : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
  have h3 : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
  simpa (disch := decide) only [h0, Finset.sum_insert, Finset.sum_singleton, h1, h2, h3,
    Finset.prod_insert, Finset.prod_singleton, add_assoc] using h

/-- Joint fourth moments in the free state are bounded by the sum of pair
products. This includes all lattice collision terms. -/
theorem CriticalState.spin_four_le (ν : CriticalState) (z : Fin 4 → Site) :
    let E (x y : Site) := ∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure
    (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) ≤
      E (z 0) (z 1) * E (z 2) (z 3) + E (z 0) (z 2) * E (z 1) (z 3) +
        E (z 0) (z 3) * E (z 1) (z 2) := by
  have hp (i j : Fin 4) :
      Tendsto (fun r => boxExpectation r criticalBeta .free
        (fun σ => localSpin .free σ (z i) * localSpin .free σ (z j)))
        atTop (𝓝 (∫ σ, spinValue σ (z i) * spinValue σ (z j) ∂ν.val.toMeasure)) := by
    simpa only [Fin.prod_univ_two'] using ν.property.tendsto_boxTupleMoment ![z i, z j]
  refine le_of_tendsto_of_tendsto (ν.property.tendsto_boxTupleMoment z)
    ((((hp 0 1).mul (hp 2 3)).add ((hp 0 2).mul (hp 1 3))).add
      ((hp 0 3).mul (hp 1 2))) ?_
  filter_upwards [eventually_subset_box (Finset.univ.image z)] with r hr
  exact freeBox_four_le r z (fun i => hr (Finset.mem_image_of_mem z (Finset.mem_univ i)))

/-- The coefficient of the product test in the fourth deficit at mesh `a`. -/
def cutoffFourthDeficit (ν : CriticalState) (p : NormalizationProbe) (a : ℝ)
    (z : Fin 4 → Site) : ℝ :=
  let C (i j : Fin 4) := cutoffSpinCorrelation ν.val p a ![z i, z j]
  C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2 - cutoffSpinCorrelation ν.val p a z

/-- Each term acquires exactly the fourth power of the same field unit. -/
theorem CriticalState.cutoffFourthDeficit_nonneg (ν : CriticalState)
    (p : NormalizationProbe) (a : ℝ) (z : Fin 4 → Site) :
    0 ≤ cutoffFourthDeficit ν p a z := by
  let c := (normalization ν p a)⁻¹ * a ^ 3
  have h := mul_le_mul_of_nonneg_left (ν.spin_four_le z) (show 0 ≤ c ^ 4 by positivity)
  simp only [cutoffFourthDeficit, cutoffSpinCorrelation, Fin.prod_univ_two']
  rw [sub_nonneg]
  exact h.trans_eq (by unfold c; ring)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
