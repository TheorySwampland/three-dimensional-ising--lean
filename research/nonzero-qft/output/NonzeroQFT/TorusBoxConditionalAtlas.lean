module

public import NonzeroQFT.TorusBoxConditional
public import Code.FrontierA.IsingTorusStationarity

/-! Identification with the squared-gradient periodic two-point function in Atlas. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.FrontierA Filter

/-- The periodic comparator expectation is exactly the dyadic two-point function
used by the Atlas Gaussian-domination and Fourier estimates. -/
theorem isingTorusTwoPoint_eq_torusBoxTwoPoint (β : ℝ) {k : ℕ} (x y : IsingDyadicTorus 3 k) :
    isingTorusTwoPoint β x y = torusBoxTwoPoint β x y := by
  unfold isingTorusTwoPoint isingTorusShiftedPartition
  simp only [add_zero]
  exact torusBox_dirichlet_twoPoint_eq β x y

/-- A uniform far-pair bound for the native Atlas periodic Gibbs measure. -/
theorem eventually_isingTorusTwoPoint_le_plus_of_far (r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∉ torusBoxImage r k,
      isingTorusTwoPoint β (0 : IsingDyadicTorus 3 k) z ≤
        boxExpectation r β .plus (fun σ => localSpin .plus σ 0) := by
  simpa only [isingTorusTwoPoint_eq_torusBoxTwoPoint] using eventually_torusBoxTwoPoint_le_plus_of_far r hβ

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
