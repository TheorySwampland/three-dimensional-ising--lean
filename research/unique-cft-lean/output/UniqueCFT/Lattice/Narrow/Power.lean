module

public import UniqueCFT.Lattice.ExternalField.Critical
public import UniqueCFT.Lattice.BubbleFinal
import UniqueCFT.Lattice.Wiring.Axial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unconditional decay for a small patch against an arbitrary distant
block. The constants do not depend on the background, domain, or pins.
The exponent is inherited from the strict square-root sliding power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing IsingI

/-- A uniform exterior odds estimate with exponent strictly above 1/2. -/
structure Power where
  b : ℕ
  C : ℝ
  α : ℝ
  hb : 2 ≤ b
  hC : 0 < C
  hα : 1 / 2 < α
  upper : α < 3 / 4
  bound : ∀ (D : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
    ∀ S T : Finset ↥D, (∀ i ∈ S, latticeRadius (i.val - o) ≤ r) →
      (∀ i ∈ T, R ≤ latticeRadius (i.val - o)) → ∀ g : ↥D → ℝ,
      CrossRatioBound (blockWeight (Harnack.coupling (graph D)) g S T)
        (1 + C * ((r : ℝ) / R) ^ α)

/-- No tangent, scale law, or field normalization enters this bound. -/
theorem exists_power (ν : CriticalState) : Nonempty Power := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_exterior_crossRatio ν
  obtain ⟨K, hK, hk⟩ := Wiring.exists_ratio_le_axial ν
  obtain ⟨α, γ, A, hα, hαγ, hγ, hA, ha⟩ := TwoPoint.root_sliding_power ν
  refine ⟨b, C * (K * A), α, hb, by positivity, hα, hαγ.trans hγ, ?_⟩
  intro D o r R hr hR S T hs ht g
  have hrR := (Nat.le_mul_of_pos_left r (show 0 < b by omega)).trans hR
  have h₁ := hk r R hr (hr.trans_le hrR)
  have h₂ := (ha r R (by exact_mod_cast hr) (by exact_mod_cast hrR)).2
  rw [Nat.floor_natCast, Nat.floor_natCast] at h₂
  apply (h D o r R hr hR S T hs ht g).mono (blockWeight_nonneg _ _ _ _)
  rw [mul_assoc C, mul_assoc K]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ hK.le)) hC.le)

namespace Power

variable (p : Power) {D : Finset Site} {S T : Finset ↥D} {r R : ℕ}

theorem positive : 0 < p.α := by linarith [p.hα]

/-- Pairwise bounds allow centering the exterior estimate at any active
site of the patch. The empty patch has a single row. -/
theorem patch (hr : 0 < r) (hR : p.b * r ≤ R)
    (hs : ∀ i ∈ S, ∀ j ∈ S, latticeRadius (j.val - i.val) ≤ r)
    (ht : ∀ i ∈ S, ∀ j ∈ T, R ≤ latticeRadius (j.val - i.val))
    (g : ↥D → ℝ) :
    CrossRatioBound (blockWeight (Harnack.coupling (graph D)) g S T)
      (1 + p.C * ((r : ℝ) / R) ^ p.α) := by
  rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · subst S
    intro u v x y
    have he : u = v := Subsingleton.elim _ _
    rw [he, mul_comm (blockWeight _ _ _ _ v x)]
    have hC := p.hC
    exact le_mul_of_one_le_left (mul_nonneg (blockWeight_nonneg _ _ _ _ _ _)
      (blockWeight_nonneg _ _ _ _ _ _)) (le_add_of_nonneg_right (by positivity))
  · exact p.bound D i.val r R hr hR S T (hs i hi) (ht i hi) g

end Power
end UniqueCFT.Narrow
end
