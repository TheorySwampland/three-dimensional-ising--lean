module

public import NonzeroQFT.TorusBoxAverage

/-! The normalized zero mode of the periodic two-point function detects
strictly positive plus-boundary magnetization at low temperature. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped BigOperators Topology

/-- A positive lower bound on the normalized zero mode is incompatible with
a vanishing plus-boundary magnetization limit. -/
theorem plusBoundaryMagnetization_pos_of_dyadicAverage_lower {β m ε : ℝ}
    (G : ∀ k, dyadicBoxTorus k → ℝ)
    (hnear : ∀ k z, G k z ≤ 1)
    (hfar : ∀ r, ∀ᶠ k in atTop, ∀ z ∉ (box r).image (intoDyadicBoxTorus k),
      G k z ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
    (hm : Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
      atTop (𝓝 m)) (hm₀ : 0 ≤ m) (hε : 0 < ε)
    (hlower : ∀ᶠ k in atTop, ε ≤ (∑ z, G k z) / Fintype.card (dyadicBoxTorus k)) :
    0 < m := by
  by_contra! h
  have hzero : m = 0 := le_antisymm h hm₀
  obtain ⟨k, hk₁, hk₂⟩ :=
    ((eventually_dyadicBoxTorus_average_lt G hnear hfar (hzero ▸ hm) hε).and hlower).exists
  exact (not_lt_of_ge hk₂) hk₁

/-- At any inverse temperature at least twice a uniform diagonal Green bound,
the singleton Gaussian-domination inequality forces a positive plus phase. -/
theorem plusBoundaryMagnetization_pos_of_dyadicSingleton {β m D : ℝ}
    (hβ : 0 < β) (hD : 2 * D ≤ β)
    (G : ∀ k, dyadicBoxTorus k → ℝ)
    (hnear : ∀ k z, G k z ≤ 1)
    (hfar : ∀ r, ∀ᶠ k in atTop, ∀ z ∉ (box r).image (intoDyadicBoxTorus k),
      G k z ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
    (hm : Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
      atTop (𝓝 m)) (hm₀ : 0 ≤ m)
    (hsingleton : ∀ᶠ k in atTop,
      1 - D / β ≤ (∑ z, G k z) / Fintype.card (dyadicBoxTorus k)) :
    0 < m := by
  have hhalf : D / β ≤ 1 / 2 := (div_le_iff₀ hβ).2 (by linarith)
  apply plusBoundaryMagnetization_pos_of_dyadicAverage_lower G hnear hfar hm hm₀
    (show (0 : ℝ) < 1 / 2 by norm_num)
  exact hsingleton.mono fun k hk => (show 1 / 2 ≤ 1 - D / β by linarith).trans hk

end ConstructiveQFT.Model.Ising3D.ScalingLimit
