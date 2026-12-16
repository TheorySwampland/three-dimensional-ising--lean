module

public import UniqueCFT.Entropy.Contact.Cut
public import UniqueCFT.Entropy.Contact.Limit
import Mathlib.Tactic.Linarith

/-! The real-valued straight-arm profile of an actual planar net.
The short-arm bound supplies all finiteness needed to convert the
two-cut identity to real numbers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra TopologicalSpace Filter
open scoped ENNReal Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {r u v w g : ℝ}

/-- Extend the positive-length contact by zero at degenerate arms. -/
def netContact (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then (cutContact Ω M r 0 u v).toReal else 0

/-- An extended nonnegative estimate for all positive finite contacts. -/
def ContactBound (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r g : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → cutContact Ω M r 0 u v ≤ ENNReal.ofReal (min u v * g)

theorem netContact_eq (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r : ℝ)
    (hu : 0 < u) (hv : 0 < v) :
    netContact Ω M r u v = (cutContact Ω M r 0 u v).toReal := ite_eq_left ⟨hu,hv⟩

theorem ContactBound.finite (he : ContactBound Ω M r g) (hu : 0 < u) (hv : 0 < v) :
    cutContact Ω M r 0 u v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he _ _ hu hv)

theorem ContactBound.ofReal_netContact (he : ContactBound Ω M r g) (hu : 0 < u) (hv : 0 < v) :
    ENNReal.ofReal (netContact Ω M r u v) = cutContact Ω M r 0 u v := by
  rw [netContact_eq _ _ _ hu hv,ENNReal.ofReal_toReal (he.finite hu hv)]

theorem netContact_nonneg (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r u v : ℝ) :
    0 ≤ netContact Ω M r u v := by
  unfold netContact
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem StraightNet.armLaw [SeparableSpace H] (hn : StraightNet Ω M r) (hΩ : ‖Ω‖ = 1)
    (hg : 0 ≤ g) (he : ContactBound Ω M r g) :
    ArmLaw (netContact Ω M r) g where
  nonneg u v _ _ := netContact_nonneg _ _ _ u v
  mono u hu := by
    intro v hv w hw hvw
    rcases hu.eq_or_lt with h | hu'
    · simp [← h,netContact]
    rcases (show 0 ≤ v from hv).eq_or_lt with h | hv'
    · rw [← h, show netContact Ω M r u 0 = 0 by simp [netContact]]
      exact netContact_nonneg _ _ _ _ _
    have hw' := hv'.trans_le hvw
    rw [netContact_eq _ _ _ hu' hv',netContact_eq _ _ _ hu' hw']
    exact ENNReal.toReal_mono (he.finite hu' hw') (hn.monotone_right u hvw)
  chain u v w hu hv hw := by
    rcases hu.eq_or_lt with h | hu'
    · simp [← h,netContact]
    rcases hv.eq_or_lt with h | hv'
    · simp [← h,netContact]
    rcases hw.eq_or_lt with h | hw'
    · simp [← h,netContact]
    have huv := add_pos hu' hv'
    have hvw := add_pos hv' hw'
    rw [netContact_eq _ _ _ hu' hvw,netContact_eq _ _ _ hv' hw',
      netContact_eq _ _ _ hu' hv',netContact_eq _ _ _ huv hw',
      ← ENNReal.toReal_add (he.finite hu' hvw) (he.finite hv' hw'),
      ← ENNReal.toReal_add (he.finite hu' hv') (he.finite huv hw'),
      hn.chain hΩ hu' hv' hw']
  bound u v hu hv := by
    have hp := mul_nonneg (le_min hu hv) hg
    unfold netContact
    split
    · next h =>
      exact (ENNReal.le_ofReal_iff_toReal_le (he.finite h.1 h.2) hp).mp (he u v h.1 h.2)
    · exact hp

end UniqueCFT.Entropy.Sweep
end
