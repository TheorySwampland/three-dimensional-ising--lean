module

public import NonzeroQFT.PlusBoxLimit
public import NonzeroQFT.TorusLowTemperatureCore

/-! The dyadic zero-mode estimate and the convergent plus-box magnetization
give a nonempty set of ordered inverse temperatures in the pinned model. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped BigOperators Topology

/-- A uniform diagonal Green bound, the singleton estimate and the finite-box
far comparison give one positive plus-boundary magnetization limit. -/
theorem exists_positive_plusBoundaryMagnetization_of_dyadicSingleton
    (G : ℝ → (k : ℕ) → dyadicBoxTorus k → ℝ)
    (hnear : ∀ β > 0, ∀ k z, G β k z ≤ 1)
    (hfar : ∀ β > 0, ∀ r, ∀ᶠ k in atTop, ∀ z ∉ (box r).image (intoDyadicBoxTorus k),
      G β k z ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
    (hsingleton : ∃ D : ℝ, ∀ β > 0, ∀ᶠ k in atTop,
      1 - D / β ≤ (∑ z, G β k z) / Fintype.card (dyadicBoxTorus k)) :
    ∃ β : ℝ, 0 ≤ β ∧ ∃ m > (0 : ℝ),
      Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m) := by
  obtain ⟨D, hD⟩ := hsingleton
  let β := max 1 (2 * D)
  have hβ : 0 < β := zero_lt_one.trans_le (le_max_left _ _)
  have hm := tendsto_boxExpectation_plus_origin hβ.le
  refine ⟨β, hβ.le, plusMagnetizationLimit β, ?_, hm⟩
  exact plusBoundaryMagnetization_pos_of_dyadicSingleton hβ (le_max_right _ _)
    (G β) (hnear β hβ) (hfar β hβ) hm (plusMagnetizationLimit_nonneg hβ.le) (hD β hβ)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
