module

public import UniqueCFT.Lattice.Narrow.Label
public import UniqueCFT.Lattice.Record.Close
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The narrow-tube estimate in the local-label form used by the
one-shell reconstruction and the fourth-root entropy modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Power

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Entropy UniqueCFT.Record

variable (p : Power) {a δ D u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ} {n : ℕ}
    {S : Finset PlaneSite} {T : Finset ↥(box n)}

theorem eventVariation (hS : S ⊆ planeBox n) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hsmall : 3 * (p.b : ℝ) * (δ + a) ≤ D)
    (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    (hfar : ∀ i ∈ planeBlock hS, ∀ j ∈ T, D ≤ a * (latticeRadius (j.val - i.val) : ℝ))
    (g : ↥(box n) → ℝ) (K : Finset ↥(box n)) (w : Pattern K) :
    EventVariation (boxJ n) g K w (planeBlock hS) T
      (p.cost (eVariationOn γ (Set.Icc u v)).toReal D * (δ + a) ^ (p.α - 1 / 2)) :=
  fun X Y hx hy => p.label_l1 hS ha hδ hD hsmall hγ ht hfar g K w X Y hx hy

/-- Integer separation version, allowing a shell radius that depends
on the chosen lattice mesh. -/
theorem eventVariation_of_radius (hS : S ⊆ planeBox n) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hsmall : 3 * (p.b : ℝ) * (δ + a) ≤ D)
    (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    {R : ℕ} (hR : D ≤ a * R)
    (hfar : ∀ i ∈ planeBlock hS, ∀ j ∈ T, R ≤ latticeRadius (j.val - i.val))
    (g : ↥(box n) → ℝ) (K : Finset ↥(box n)) (w : Pattern K) :
    EventVariation (boxJ n) g K w (planeBlock hS) T
      (p.cost (eVariationOn γ (Set.Icc u v)).toReal D * (δ + a) ^ (p.α - 1 / 2)) :=
  p.eventVariation hS ha hδ hD hsmall hγ ht
    (fun i hi j hj => hR.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hfar i hi j hj)) ha.le)) g K w

/-- The fourth-root entropy modulus leaves a strictly positive power. -/
theorem quarter_cost (L : ℝ) {K s : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hs : 0 ≤ s) :
    (K * (p.cost L D * s ^ (p.α - 1 / 2))) ^ (1 / 4 : ℝ) =
      (K * p.cost L D) ^ (1 / 4 : ℝ) * s ^ ((2 * p.α - 1) / 8) := by
  have hC := p.hC
  have hc : 0 ≤ p.cost L D := by unfold cost; positivity
  rw [← mul_assoc, Real.mul_rpow (mul_nonneg hK hc) (Real.rpow_nonneg hs _),
    ← Real.rpow_mul hs, show (p.α - 1 / 2) * (1 / 4) = (2 * p.α - 1) / 8 by ring]

theorem quarter_pos : 0 < (2 * p.α - 1) / 8 := by linarith [p.hα]

end UniqueCFT.Narrow.Power
end
