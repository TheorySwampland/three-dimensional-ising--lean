module

public import UniqueCFT.Entropy.Pulse.Notch
public import UniqueCFT.Entropy.Pulse.Platform
import Mathlib.Tactic.Linarith

/-! The cost of excising a notch is bounded by twice a straight-cut
cost. The two increments at equal displacements can be compared before
the supremum or by the mixed inequality for the full charges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open Geometry Geometry.Wedge PulseWord PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B G M T X : VonNeumannAlgebra H}

/-- A reflected cost comparison controls the possible loss from a
background lying on either side of the straight line. -/
theorem charge_double (hΩ : ‖Ω‖ = 1) (h₁ : A ≤ M) (h₂ : M ≤ B)
    (h₃ : A ≤ G) (h₄ : G ≤ T) (h₅ : B ≤ T) (ha : Apart T X)
    (hc : chargeAt Ω A M X ≤ chargeAt Ω M B X) :
    chargeAt Ω G T X ≤ chargeAt Ω M T X + chargeAt Ω M T X := by
  have h := chargeAt_le_of_interval hΩ h₃ le_rfl (ha.mono h₄ le_rfl) ha
  have hm := chargeAt_subadditive hΩ ha h₁ (h₂.trans h₅)
  have hu := chargeAt_le_of_interval hΩ le_rfl h₅ (ha.mono (h₂.trans h₅) le_rfl) ha
  exact h.trans (hm.trans (add_le_add (hc.trans hu) le_rfl))

def radiusProfile (g : Wedge.Profile) (c : ℝ) : Wedge.Profile := fun x => |g x - c|

/-- The only pressure comparison needed for a notch. -/
def ReflectedCost (N : Net H) (Ω : H) : Prop :=
  ∀ {g : Wedge.Profile} {c : ℝ} {X : VonNeumannAlgebra H}, Continuous g →
    (∃ M : ℝ, ∀ x, |g x| ≤ M) →
    Apart (N.alg (opposite (Wedge.const c + radiusProfile g c))) X →
    chargeAt Ω (N.alg (opposite (Wedge.const c - radiusProfile g c)))
        (N.alg (opposite (Wedge.const c))) X ≤
      chargeAt Ω (N.alg (opposite (Wedge.const c)))
        (N.alg (opposite (Wedge.const c + radiusProfile g c))) X

variable {N : Net H} {g : Wedge.Profile} {c : ℝ}

theorem ReflectedCost.estimate (hc : ReflectedCost N Ω) (hΩ : ‖Ω‖ = 1)
    (hg : Continuous g) (hb : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (ht : N.alg (opposite (Wedge.const c + radiusProfile g c)) ≤ T)
    (ha : Apart T X) :
    chargeAt Ω (N.alg (opposite g)) T X ≤
      chargeAt Ω (N.alg (opposite (Wedge.const c))) T X +
        chargeAt Ω (N.alg (opposite (Wedge.const c))) T X := by
  have hm : Monotone (fun f => N.alg (opposite f)) :=
    fun _ _ h => N.mono (preimage_mono (region_anti (neg_le_neg h)))
  have hl : 0 ≤ radiusProfile g c := fun _ => abs_nonneg _
  refine charge_double hΩ (hm (sub_le_self _ hl)) (hm (le_add_of_nonneg_right hl))
    (hm ?_) ((hm ?_).trans ht) ht ha (hc hg hb (ha.mono ht le_rfl))
  · intro x
    change c - |g x - c| ≤ g x
    linarith only [neg_le_abs (g x - c)]
  · intro x
    change g x ≤ c + |g x - c|
    linarith only [le_abs_self (g x - c)]

theorem ReflectedCost.finite (hc : ReflectedCost N Ω) (hΩ : ‖Ω‖ = 1)
    (hg : Continuous g) (hb : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (ht : N.alg (opposite (Wedge.const c + radiusProfile g c)) ≤ T)
    (ha : Apart T X)
    (hs : chargeAt Ω (N.alg (opposite (Wedge.const c))) T X ≠ ⊤) :
    chargeAt Ω (N.alg (opposite g)) T X ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hs,hs⟩) (hc.estimate hΩ hg hb ht ha)

end UniqueCFT.Entropy.Pulse.Capped
end
