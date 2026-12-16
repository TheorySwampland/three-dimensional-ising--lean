module

public import UniqueCFT.Lattice.Narrow.Plane
public import UniqueCFT.Lattice.Narrow.Cost
public import UniqueCFT.Lattice.Mixing.Narrow
import Mathlib.Tactic.Positivity

/-! Classical estimate for the two labels used to reconstruct the quantum
reading. The bound holds for every individual assignment of the prior pins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Power

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Entropy UniqueCFT.Mixing

variable (p : Power) {a δ D u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ} {n : ℕ}
    {S : Finset PlaneSite} {T : Finset ↥(box n)}

/-- The trace-distance input for arbitrary local labels on the tube and
the far block. The right-hand side is independent of both label spaces. -/
theorem label_l1 (hS : S ⊆ planeBox n) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hsmall : 3 * (p.b : ℝ) * (δ + a) ≤ D)
    (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    (hfar : ∀ i ∈ planeBlock hS, ∀ j ∈ T, D ≤ a * (latticeRadius (j.val - i.val) : ℝ))
    (g : ↥(box n) → ℝ) (K : Finset ↥(box n)) (w : ↥K → Bool)
    {A B : Type*} [Fintype A] [Fintype B] (X : BoxConfig n → A) (Y : BoxConfig n → B)
    (hX : ∀ x, EventLocal (planeBlock hS) {σ | X σ = x})
    (hY : ∀ y, EventLocal T {σ | Y σ = y}) :
    (∑ x, ∑ y, |pinnedProb (Record.boxJ n) g K w ({σ | X σ = x} ∩ {σ | Y σ = y}) -
      pinnedProb (Record.boxJ n) g K w {σ | X σ = x} *
        pinnedProb (Record.boxJ n) g K w {σ | Y σ = y}|) ≤
      p.cost (eVariationOn γ (Set.Icc u v)).toReal D * (δ + a) ^ (p.α - 1 / 2) := by
  obtain ⟨m, P, hm, hp, hc, ho⟩ := p.cover hS ha hδ hD hsmall hγ ht hfar
  have hC := p.hC
  have he : 0 ≤ p.C * (3 * (δ + a) / D) ^ p.α := by positivity
  have hs := pinned_label_l1_of_cover (Record.boxJ n) g K w (planeBlock hS) T
    (Finset.range m) P he hp hc ho X Y hX hY
  rw [Finset.card_range] at hs
  exact hs.trans (p.cost_bound (add_pos_of_nonneg_of_pos hδ ha) hD hsmall hm)

end UniqueCFT.Narrow.Power
end
