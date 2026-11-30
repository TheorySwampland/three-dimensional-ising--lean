module

public import NonzeroQFT.AtlasBoxPlus
public import NonzeroQFT.PlusBoxLimit
public import Code.Ising.Magnetization

/-!
Identify the comparator critical inverse temperature with the magnetization threshold in
Deicyde/atlas-lean, commit `035e1808ca0c8983682b74153a02628d616d77ce`.
The comparator supplies full-sequence plus-box convergence. Atlas's chosen
plus state has the same origin mean by its weak subsequence and the finite-box
expectation identity.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- The origin magnetization in Atlas's weak subsequence equals the full
sequence limit of the comparator plus boxes. -/
theorem plusMagnetizationLimit_eq_atlas_magnetization {β : ℝ} (hβ : 0 ≤ β) :
    plusMagnetizationLimit β = StatMech.Ising.magnetization 3 β := by
  let origin := StatMech.Percolation.origin 3
  let Ω := StatMech.ConfigSpace (StatMech.Lattice.Site 3)
  let f : BoundedContinuousFunction Ω ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => StatMech.Ising.spin ω origin)
    (by
      change Continuous (fun ω : Ω => if ω origin then (1 : ℝ) else -1)
      exact (continuous_of_discreteTopology : Continuous (fun b : Bool => if b then (1 : ℝ) else -1)).comp
        (continuous_apply origin)) 1
    (fun ω => by simpa only [Real.norm_eq_abs] using StatMech.Ising.abs_spin_le_one ω origin)
  obtain ⟨φ, hφ, hconv⟩ := StatMech.Ising.plusState_isInfiniteVolumeState 3 β 0
  have hAtlas := hconv.tendsto_integral f
  change Tendsto (fun r => ∫ ω, StatMech.Ising.spin ω origin
      ∂((StatMech.Ising.plusMeasure 3 (φ r) β 0).toMeasure)) atTop
    (𝓝 (StatMech.Ising.magnetization 3 β)) at hAtlas
  exact tendsto_nhds_unique ((tendsto_boxExpectation_plus_origin hβ).comp hφ.tendsto_atTop)
    (hAtlas.congr (fun r => (boxExpectation_plus_origin_eq_atlas β (φ r)).symm))

/-- The actual plus-box sequences have the same full limit at each temperature
that occurs in the definition of the comparator critical point. -/
theorem tendsto_plusBoxOrigin_to_atlas_magnetization {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
      atTop (𝓝 (StatMech.Ising.magnetization 3 β)) := by
  rw [← plusMagnetizationLimit_eq_atlas_magnetization hβ]
  exact tendsto_boxExpectation_plus_origin hβ

/-- The comparator and Atlas infima defining the onset of magnetization agree. -/
theorem criticalBeta_eq_atlas_betaC : criticalBeta = StatMech.Ising.betaC 3 := by
  rw [criticalBeta_eq_sInf_plusMagnetizationLimit]
  unfold StatMech.Ising.betaC StatMech.Ising.positiveMagnetizationSet
  apply congrArg sInf
  ext β
  constructor <;> rintro ⟨hβ, hpos⟩
  · exact ⟨hβ, (plusMagnetizationLimit_eq_atlas_magnetization hβ) ▸ hpos⟩
  · exact ⟨hβ, (plusMagnetizationLimit_eq_atlas_magnetization hβ).symm ▸ hpos⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
