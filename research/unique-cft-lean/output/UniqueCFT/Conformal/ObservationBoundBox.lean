module

public import UniqueCFT.Conformal.ObservationBoundProjection
public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.Observation.Grid
public import UniqueCFT.Lattice.Observation.CellGibbs
public import UniqueCFT.Observation.MixtureMarginal

/-! Exact restriction of a free Gibbs law to a fixed list of sensors.
The resulting weights are the same cylinder probabilities that enter
the definition of a critical state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTModel.Ising3D Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (graph)
open IsingI.Harnack

variable {S D : Finset Site} {r : ℕ}

def boxPattern (hS : S ⊆ D) (σ : ↥D → Bool) (i : ↥S) := σ ⟨i.val, hS i.property⟩

theorem boxCylinder_eq_pushMass (hS : S ⊆ box r) :
    boxCylinderProbability criticalBeta r S =
      pushMass (Gibbs.gridPrior (box r)) (boxPattern hS) := by
  classical
  funext ρ
  let F (σ : BoxConfig r) := if boxPattern hS σ = ρ then (1 : ℝ) else 0
  have he : boxCylinderProbability criticalBeta r S ρ = boxExpectation r criticalBeta .free F := by
    unfold boxCylinderProbability
    apply congrArg (boxExpectation r criticalBeta .free)
    funext σ
    unfold F
    refine if_congr ⟨fun h => funext fun i => ?_, fun h i => ⟨hS i.property, congrFun h i⟩⟩ rfl rfl
    obtain ⟨_, hv⟩ := h i
    exact hv
  refine he.trans ((Mixing.average_eq_boxExpectation r F).symm.trans ?_)
  refine (integral_gibbsLaw (coupling (graph (box r))) 0 F).symm.trans ?_
  refine (integral_finiteLaw (Gibbs.gridPrior_nonneg (box r)) F).trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : boxPattern hS σ = ρ <;> simp [F, h]

theorem boxCylinder_nonneg (hS : S ⊆ box r) (ρ : Pattern S) :
    0 ≤ boxCylinderProbability criticalBeta r S ρ := by
  rw [boxCylinder_eq_pushMass hS]
  exact pushMass_nonneg _ _ (Gibbs.gridPrior_nonneg _) ρ

theorem boxCylinder_sum (hS : S ⊆ box r) :
    ∑ ρ, boxCylinderProbability criticalBeta r S ρ = 1 := by
  rw [boxCylinder_eq_pushMass hS]
  exact pushMass_sum _ _ (Gibbs.gridPrior_sum _)

theorem measurePreserving_boxPattern (hS : S ⊆ box r) :
    MeasurePreserving (boxPattern hS) (finiteLaw (Gibbs.gridPrior (box r)))
      (finiteLaw (boxCylinderProbability criticalBeta r S)) := by
  classical
  have hm := measurable_of_finite (boxPattern hS)
  refine ⟨hm, Measure.ext_of_singleton fun ρ => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _), finiteLaw_singleton,
    boxCylinder_eq_pushMass hS, pushMass, finiteLaw, Measure.sum_apply_of_countable, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun σ _ => mul_nonneg (Gibbs.gridPrior_nonneg _ σ)
      (by split <;> simp))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ (hm (measurableSet_singleton _)),
    smul_eq_mul, ENNReal.ofReal_mul (Gibbs.gridPrior_nonneg _ σ)]
  by_cases h : boxPattern hS σ = ρ <;> simp [Set.indicator, h]

end UniqueCFT.Observation.Spin
end
