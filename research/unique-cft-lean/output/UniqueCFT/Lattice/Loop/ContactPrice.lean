module

public import UniqueCFT.Lattice.Loop.ContactStrip
public import UniqueCFT.Lattice.Curve.Decomposition
import Mathlib.Tactic.Linarith

/-! Two common geometric cost coefficients for the two stages of the
cut. The first stage uses at most four openings. Each concave opening
can be reversed and split once into two terminal disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Curve

def portPrice (ρ₂ : ℝ) :=
  (14+2 : ℝ)*(1+(20+2000*(ρ₂^2/200))/(ρ₂^2/200))^2 + 2*1

def gatePrice (ρ ρ₂ : ℝ) :=
  (14+4 : ℝ)*(1+(20+2000*(ρ^2/200))/(ρ^2/200))^2 + 4*portPrice ρ₂

theorem portPrice_one (ρ₂ : ℝ) : 1 ≤ portPrice ρ₂ := by
  unfold portPrice
  linarith only [sq_nonneg (1+(20+2000*(ρ₂^2/200))/(ρ₂^2/200))]

theorem portPrice_eq {ρ₂ : ℝ} (g : Gate) (hR : g.R = 20)
    (hδ : g.δ = ρ₂^2/200) (hn : g.count = 2) : g.price 1 = portPrice ρ₂ := by
  simp only [Gate.price,hR,hδ,hn,Nat.cast_ofNat,portPrice]

theorem gatePrice_le {ρ ρ₂ : ℝ} (g : Gate) (hR : g.R = 20)
    (hδ : g.δ = ρ^2/200) (hn : g.count ≤ 4) :
    g.price (portPrice ρ₂) ≤ gatePrice ρ ρ₂ := by
  have h₄ : (g.count : ℝ) ≤ 4 := by exact_mod_cast hn
  rw [Gate.price,hR,hδ,gatePrice]
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₄) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans (portPrice_one ρ₂)))

/-- A geometric construction independent of the mesh and the allowed
set of terminal radii. -/
def TrackBridges : Prop :=
  ∀ {allowed : ℝ → Prop} {m d r ρ ρ₂ : ℝ} {both : Bool} {A B U V : Set ℂ},
    ContactRange d r → Flanks d r m A B → Track d r m both (A ∩ B) →
    U ⊆ A \ B → V ⊆ B \ A →
    (∀ z ∈ closure (A \ B), 2*ρ ≤ side m z) →
    (∀ z ∈ closure (B \ A), side m z ≤ -(2*ρ)) →
    0 < ρ → 200*ρ ≤ lineWidth → 0 < ρ₂ → 200*ρ₂ ≤ ρ → allowed ρ → allowed ρ₂ →
    Bridge allowed (gatePrice ρ ρ₂) ∅ (A ∩ B) U V

end UniqueCFT.Entropy.Sweep.ArcLoop
end
