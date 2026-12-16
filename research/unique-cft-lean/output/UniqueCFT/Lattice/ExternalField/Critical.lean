module

public import UniqueCFT.Lattice.ExternalField.Conditioning
public import UniqueCFT.Lattice.ExternalField.Uniform
public import UniqueCFT.Lattice.Mixing.Extreme
public import UniqueCFT.Lattice.Wiring.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mixing from a patch to the exterior

A single dilation and multiplicative constant work for all finite
subdomains, all real background fields, and all additional conditioning
patterns. Neither block needs to fill its allowed region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI
open IsingI.BoxHit (density)

theorem crossRatioBound_of_wire_linear {V : Type*} [Fintype V] (J : V → V → ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (g : V → ℝ) (S T : Finset V) (hST : Disjoint S T)
    {d : ℝ} (hd : d ≤ 1 / 2)
    (hw : ∀ t : ℝ, 0 < t → Wiring.wirePair J (pinField S t) (pinField T t) ≤ d) :
    CrossRatioBound (blockWeight J g S T) (1 + 16 * d) := by
  have h₀ : 0 ≤ d := (Wiring.wirePair_nonneg hJ
    (pinField_nonneg S zero_le_one) (pinField_nonneg T zero_le_one)).trans (hw 1 zero_lt_one)
  exact (crossRatioBound_of_wire J hJ g S T hST (by linarith only [hd]) hw).mono
    (blockWeight_nonneg J g S T) (odds_le_linear h₀ hd)

variable {D : Finset Site} {o : Site} {r : ℕ}

theorem pinField_onBox (S : Finset ↥D) (t : ℝ)
    (hS : ∀ i ∈ S, latticeRadius (i.val - o) ≤ r) :
    Wiring.OnBox o r (pinField S t) :=
  fun i hi => ite_eq_right fun h => hi.not_ge (hS i h)

theorem pinField_beyond (T : Finset ↥D) (t : ℝ)
    (hT : ∀ i ∈ T, r ≤ latticeRadius (i.val - o)) :
    Wiring.Beyond o r (pinField T t) :=
  fun i hi => ite_eq_right fun h => hi.not_ge (hT i h)

/-- Uniform two-block mixing with the near block in a cube and the
far block outside a larger concentric cube. -/
def ExteriorCrossRatio (ν : CriticalState) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (D : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
    ∀ S T : Finset ↥D, (∀ i ∈ S, latticeRadius (i.val - o) ≤ r) →
      (∀ i ∈ T, R ≤ latticeRadius (i.val - o)) → ∀ g : ↥D → ℝ,
      CrossRatioBound (blockWeight (Harnack.coupling (graph D)) g S T)
        (1 + C * Real.sqrt (density ν R / density ν r))

theorem exists_exterior_crossRatio (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧ ExteriorCrossRatio ν b C := by
  obtain ⟨a, C, _, hC, hwire⟩ := Wiring.exists_exterior ν
  obtain ⟨c, hc, hsmall⟩ := exists_density_cost_le_half ν C
  refine ⟨max a c, 16 * C, hc.trans (le_max_right _ _), by positivity, ?_⟩
  intro D o r R hr hR S T hS hT g
  have haR := (Nat.mul_le_mul_right r (le_max_left _ _)).trans hR
  have hcR := (Nat.mul_le_mul_right r (le_max_right _ _)).trans hR
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h₂ := (Nat.mul_le_mul_right r hc).trans hcR
    have := (hT i hj).trans (hS i hi)
    omega
  rw [mul_assoc]
  exact crossRatioBound_of_wire_linear _ (Harnack.coupling_nonneg _) g S T hST
    (hsmall r R hr hcR) fun t ht =>
      hwire D o r R hr haR _ _ (pinField_nonneg S ht.le) (pinField_nonneg T ht.le)
        (pinField_onBox S t hS) (pinField_beyond T t hT)

/-- The same estimate after fixing any other spins. The density ratio
is computed on the original lattice, independent of the conditioning. -/
theorem ExteriorCrossRatio.pinned {ν : CriticalState} {b : ℕ} {C : ℝ}
    (h : ExteriorCrossRatio ν b C) (D : Finset Site) (o : Site) (r R : ℕ)
    (hr : 0 < r) (hR : b * r ≤ R) (S T : Finset ↥D)
    (hS : ∀ i ∈ S, latticeRadius (i.val - o) ≤ r)
    (hT : ∀ i ∈ T, R ≤ latticeRadius (i.val - o))
    (g : ↥D → ℝ) (U : Finset ↥D) (w : ↥U → Bool) :
    CrossRatioBound (pinnedBlockWeight (Harnack.coupling (graph D)) g S T U w)
      (1 + C * Real.sqrt (density ν R / density ν r)) :=
  crossRatioBound_pinnedBlockWeight _ g S T U w (h D o r R hr hR S T hS hT)

end UniqueCFT.Mixing
end
