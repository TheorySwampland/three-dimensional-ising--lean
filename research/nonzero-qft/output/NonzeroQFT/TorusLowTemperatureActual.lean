module

public import NonzeroQFT.TorusBoxConditionalAtlas
public import NonzeroQFT.TorusLowTemperature
public import NonzeroQFT.TorusLowTemperatureDyadic

/-! Existence of a positive three-dimensional plus phase by the singleton
Gaussian-domination bound on the zero mode of the periodic correlation. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter StatMech.FrontierA
open scoped Topology

/-- At some inverse temperature, the plus-boundary box magnetization has a
strictly positive thermodynamic limit. -/
theorem exists_positive_plusBoundaryMagnetization_of_dyadicTori :
    ∃ β : ℝ, 0 ≤ β ∧ ∃ m > (0 : ℝ),
      Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m) := by
  let G (β : ℝ) (k : ℕ) (z : dyadicBoxTorus k) := isingTorusTwoPoint β 0 z
  refine exists_positive_plusBoundaryMagnetization_of_dyadicSingleton G ?_ ?_ ?_
  · exact fun β _ k z => isingTorusTwoPoint_le_one_dyadic β (0 : dyadicBoxTorus k) z
  · exact fun β hβ r => eventually_isingTorusTwoPoint_le_plus_of_far r hβ.le
  · obtain ⟨D, _, hD⟩ := exists_isingTorusAverage_lower_of_singleton
    exact ⟨D, fun β hβ => Eventually.of_forall fun k => hD k β hβ⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
