module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import NonzeroQFT.TorusZeroMode
public import Mathlib.Data.ZMod.Basic

/-! The exceptional vertices for the periodic Ising two-point bound are the
image of a fixed lattice cube. Its cardinality is uniformly bounded even before
the cube embeds in the torus. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology BigOperators

/-- The three-dimensional torus of side length 2^(k+2). -/
abbrev dyadicBoxTorus (k : ℕ) := Fin 3 → ZMod (2 ^ (k + 2))

/-- Reduce the spatial coordinates modulo the side length of the torus. -/
def intoDyadicBoxTorus (k : ℕ) (x : Site) : dyadicBoxTorus k :=
  fun i => (x i : ZMod (2 ^ (k + 2)))

theorem tendsto_dyadicBoxTorus_card :
    Tendsto (fun k => Fintype.card (dyadicBoxTorus k)) atTop atTop := by
  have hside : Tendsto (fun k : ℕ => 2 ^ (k + 2) : ℕ → ℕ) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 2)
  refine tendsto_atTop_mono (fun k => ?_) hside
  change 2 ^ (k + 2) ≤ Fintype.card (Fin 3 → ZMod (2 ^ (k + 2)))
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  simpa only [pow_one] using
    (pow_le_pow_right₀ (Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ))) (by decide : 1 ≤ 3))

/-- Vanishing plus-box magnetization forces the spatially averaged periodic
two-point function to vanish from above. -/
theorem eventually_dyadicBoxTorus_average_lt {β : ℝ}
    (G : ∀ k, dyadicBoxTorus k → ℝ) (hnear : ∀ k z, G k z ≤ 1)
    (hfar : ∀ r, ∀ᶠ k in atTop, ∀ z ∉ (box r).image (intoDyadicBoxTorus k),
      G k z ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
    (hm : Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∑ z, G k z) / Fintype.card (dyadicBoxTorus k) < ε :=
  eventually_torusAverage_lt_of_farBound G (fun r k => (box r).image (intoDyadicBoxTorus k))
    (fun r => (box r).card) _ tendsto_dyadicBoxTorus_card
    (fun _ _ => Finset.card_image_le) hnear hfar hm hε

end ConstructiveQFT.Model.Ising3D.ScalingLimit
