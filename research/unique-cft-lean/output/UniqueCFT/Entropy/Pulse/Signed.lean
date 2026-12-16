module

public import UniqueCFT.Entropy.Pulse.Charge
import Mathlib.Tactic.Linarith

/-!
# Signed charges of a pointed family of rail pairs

The parameter order means that both exterior algebras grow. A common
lower pair suffices, even when there is no global minimum. The signed
measurement uses finite inclusion increments and never assigns an
absolute entropy to an unbounded pair of wedges.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι : Type*} [Preorder ι]

/-- Two monotone families and one common exterior cap. -/
structure RailData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : Type*) [Preorder ι] where
  upper : ι → VonNeumannAlgebra H
  lower : ι → VonNeumannAlgebra H
  cap : VonNeumannAlgebra H
  upper_mono : Monotone upper
  lower_mono : Monotone lower
  common : ∀ i j : ι, ∃ k : ι, k ≤ i ∧ k ≤ j
  apart : ∀ i, Apart (upper i) (lower i)
  upper_cap : ∀ i, Apart (upper i) cap
  lower_cap : ∀ i, Apart (lower i) cap
  upper_test : ∀ i, Approximable (upper i)
  lower_test : ∀ i, Approximable (lower i)
  cap_test : Approximable cap

/-- Only successive increments of opposite sides need to commute as
measurements. The finite-window criterion proves this property. -/
structure RailFamily (Ω : H) (ι : Type*) [Preorder ι] extends RailData H ι where
  mixed : ∀ {i j k : ι}, i ≤ j → j ≤ k → Balanced Ω (upper j) (upper k) (lower i) (lower j)
  finite : ∀ {i j : ι}, i ≤ j → railCharge Ω cap (upper i) (upper j) (lower i) (lower j) ≠ ⊤

namespace RailFamily

variable (r : RailFamily Ω ι) {i j k : ι}

/-- The real value is used only on ordered pairs. -/
def cost (i j : ι) : ℝ :=
  (railCharge Ω r.cap (r.upper i) (r.upper j) (r.lower i) (r.lower j)).toReal

theorem cost_add (v : Vacuum Ω) (hij : i ≤ j) (hjk : j ≤ k) :
    r.cost i k = r.cost i j + r.cost j k := by
  unfold cost
  rw [railCharge_add v (r.upper_mono hij) (r.upper_mono hjk)
    (r.lower_mono hij) (r.lower_mono hjk) (r.apart k) (r.upper_cap k) (r.lower_cap k)
    (r.upper_test j) (r.upper_test k) (r.lower_test i) (r.lower_test j)
    r.cap_test (r.mixed hij hjk), ENNReal.toReal_add (r.finite hij) (r.finite hjk)]

def base (i j : ι) : ι := (r.common i j).choose

theorem base_le_left (i j : ι) : r.base i j ≤ i := (r.common i j).choose_spec.1

theorem base_le_right (i j : ι) : r.base i j ≤ j := (r.common i j).choose_spec.2

/-- Signed cost relative to the designated flat pair. -/
def signed (flat i : ι) : ℝ :=
  r.cost (r.base flat i) i - r.cost (r.base flat i) flat

@[simp] theorem signed_self (i : ι) : r.signed i i = 0 := sub_self _

/-- Any common lower pair computes the same measurement. -/
theorem signed_eq (v : Vacuum Ω) (hki : k ≤ i) (hkj : k ≤ j) :
    r.signed i j = r.cost k j - r.cost k i := by
  obtain ⟨l,hl,hb⟩ := r.common k (r.base i j)
  unfold signed
  linarith only [r.cost_add v hl hki, r.cost_add v hl hkj,
    r.cost_add v hb (r.base_le_left i j), r.cost_add v hb (r.base_le_right i j)]

theorem signed_add (v : Vacuum Ω) (flat : ι) (hij : i ≤ j) :
    r.signed flat j = r.signed flat i + r.cost i j := by
  obtain ⟨l,hl,hi⟩ := r.common flat i
  rw [r.signed_eq v hl (hi.trans hij), r.signed_eq v hl hi, r.cost_add v hi hij]
  exact add_sub_right_comm _ _ _

theorem signed_upper (v : Vacuum Ω) (flat : ι) (hij : i ≤ j) (he : r.lower i = r.lower j) :
    r.signed flat j = r.signed flat i +
      (chargeAt Ω (r.upper i) (r.upper j) (join (r.lower i) r.cap)).toReal := by
  rw [r.signed_add v flat hij, cost, railCharge, ← he, chargeAt_self, add_zero]

theorem signed_lower (v : Vacuum Ω) (flat : ι) (hij : i ≤ j) (he : r.upper i = r.upper j) :
    r.signed flat j = r.signed flat i +
      (chargeAt Ω (r.lower i) (r.lower j) (join (r.upper i) r.cap)).toReal := by
  rw [r.signed_add v flat hij, cost, railCharge, ← he, chargeAt_self, zero_add]

end RailFamily
end UniqueCFT.Entropy.PulseWord.Algebra
end
