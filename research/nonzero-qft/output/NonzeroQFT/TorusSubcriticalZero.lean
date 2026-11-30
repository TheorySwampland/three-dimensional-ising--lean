module

public import NonzeroQFT.PlusBoxLimit
public import NonzeroQFT.TorusBoxAverage
public import NonzeroQFT.TorusBoxConditionalAtlas
public import NonzeroQFT.TorusLowTemperatureDyadic

/-! The periodic zero mode disappears below the comparator's plus-boundary
critical point. The estimate uses only the plus magnetization of a fixed cube. -/

public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter StatMech.FrontierA

theorem eventually_isingTorusFourierZero_lt_of_lt_criticalBeta {β : ℝ}
    (hβ : 0 ≤ β) (hsub : β < criticalBeta) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (finiteTorusFourierCoeff (fun z : IsingDyadicTorus 3 k => isingTorusTwoPoint β 0 z) 0).re /
        Fintype.card (IsingDyadicTorus 3 k) < ε := by
  simp only [zeroFourierCoeff_re]
  exact eventually_dyadicBoxTorus_average_lt (fun k z => isingTorusTwoPoint (k := k) β 0 z)
    (fun _ z => isingTorusTwoPoint_le_one_dyadic β 0 z)
    (fun r => eventually_isingTorusTwoPoint_le_plus_of_far r hβ)
    (tendsto_boxExpectation_plus_origin_zero_of_lt_criticalBeta hβ hsub) hε

end ConstructiveQFT.Model.Ising3D.ScalingLimit
