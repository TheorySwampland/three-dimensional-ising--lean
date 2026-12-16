module

public import UniqueCFT.Lattice.ExternalField.Critical
public import UniqueCFT.Lattice.Wiring.Double
import Mathlib.Tactic.Positivity

/-!
# Two-patch mixing with different radii

The zero-field correlation on the original domain controls the odds of
two arbitrary patterns even if an additional set of spins is pinned.
Both enlarged cubes must be present in the original domain.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI WireBound
open IsingI.BoxHit (density)

/-- Control by the finite-domain two-point function with one scale
factor for each patch. -/
def DoubleCrossRatio (ν : CriticalState) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (D : Finset Site) (o p : Site) (s t : ℕ), 0 < s → 0 < t →
    translate o (box (b * s)) ⊆ D → translate p (box (b * t)) ⊆ D →
    b * s + b * t ≤ latticeRadius (p - o) →
    ∀ S T : Finset ↥D, (∀ i ∈ S, latticeRadius (i.val - o) ≤ s) →
      (∀ i ∈ T, latticeRadius (i.val - p) ≤ t) → ∀ g : ↥D → ℝ,
      CrossRatioBound (blockWeight (Harnack.coupling (graph D)) g S T)
        (1 + C / (Real.sqrt (density ν s) * Real.sqrt (density ν t)) * G D o p)

theorem exists_double_crossRatio (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧ DoubleCrossRatio ν b C := by
  obtain ⟨a, C, _, hC, hwire⟩ := Wiring.exists_double ν
  obtain ⟨c, hc, hsmall⟩ := exists_double_cost_le_half ν hC
  refine ⟨max a c, 16 * C, hc.trans (le_max_right _ _), by positivity, ?_⟩
  intro D o p s t hs ht ho hp hfar S T hS hT g
  have has := Nat.mul_le_mul_right s (le_max_left a c)
  have hat := Nat.mul_le_mul_right t (le_max_left a c)
  have hcs := Nat.mul_le_mul_right s (le_max_right a c)
  have hct := Nat.mul_le_mul_right t (le_max_right a c)
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hdist := radius_triangle p i.val o
    rw [radius_symm p i.val] at hdist
    have hs₂ := Nat.mul_le_mul_right s hc
    have ht₂ := Nat.mul_le_mul_right t hc
    have hso := hS i hi
    have htp := hT i hj
    omega
  have hcost := hsmall D o p s t hs ht ((Nat.add_le_add hcs hct).trans hfar)
  have hbound := hwire D o p s t hs ht ((cube_mono o has).trans ho) ((cube_mono p hat).trans hp)
    ((Nat.add_le_add has hat).trans hfar)
  rw [mul_div_assoc, mul_assoc]
  exact crossRatioBound_of_wire_linear _ (Harnack.coupling_nonneg _) g S T hST hcost
    fun r hr => hbound _ _ (pinField_nonneg S hr.le) (pinField_nonneg T hr.le)
      (pinField_onBox S r hS) (pinField_onBox T r hT)

/-- The observed spins can be conditioned on any additional pattern.
The right side retains the original free-domain correlation. -/
theorem DoubleCrossRatio.pinned {ν : CriticalState} {b : ℕ} {C : ℝ}
    (h : DoubleCrossRatio ν b C) (D : Finset Site) (o p : Site) (s t : ℕ)
    (hs : 0 < s) (ht : 0 < t)
    (ho : translate o (box (b * s)) ⊆ D) (hp : translate p (box (b * t)) ⊆ D)
    (hfar : b * s + b * t ≤ latticeRadius (p - o)) (S T : Finset ↥D)
    (hS : ∀ i ∈ S, latticeRadius (i.val - o) ≤ s)
    (hT : ∀ i ∈ T, latticeRadius (i.val - p) ≤ t)
    (g : ↥D → ℝ) (U : Finset ↥D) (w : ↥U → Bool) :
    CrossRatioBound (pinnedBlockWeight (Harnack.coupling (graph D)) g S T U w)
      (1 + C / (Real.sqrt (density ν s) * Real.sqrt (density ν t)) * G D o p) :=
  crossRatioBound_pinnedBlockWeight _ g S T U w (h D o p s t hs ht ho hp hfar S T hS hT)

end UniqueCFT.Mixing
end
