module

public import UniqueCFT.Entropy.Pulse.MovingLimit

/-!
# Comparing a remote background to a single flat rectangle

For an upper bound only the added openings and the two interior joins
are required. The exterior equalities for a compact background and
the two-sided exact price are not needed. The testing algebra may be
exhausted by a different compact matrix sequence at each fixed cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {U V X A B Y : VonNeumannAlgebra H}

/-- The first two joins identify the actual deformed wedges with
commutants. The middle inequality uses the added openings on one
side of the plane. The last comparison uses the flat test. -/
structure UpperRectangle (Ω : H) (U V X A B Y : VonNeumannAlgebra H) where
  large : VonNeumannAlgebra H
  left : ℕ → VonNeumannAlgebra H
  right : ℕ → VonNeumannAlgebra H
  mirror : VonNeumannAlgebra H
  cover : X ≤ large
  test : (spatialGain Ω).test large
  apart : Apart (cap A Y) large
  before : join (cap A Y) large = U.commutant
  after : join (cap B Y) large = V.commutant
  added : ∀ᶠ n in atTop, AddedPair Ω (cap B Y) (cap A Y) large Y (left n) (right n) mirror
  negligible : Tendsto (fun n => chargeAt Ω (join (cap A Y) Y)
    (join (join (cap A Y) Y) (left n)) (right n)) atTop (𝓝 0)

theorem UpperRectangle.bound (d : UpperRectangle Ω U V X A B Y)
    (v : Vacuum Ω) (hab : A ≤ B) (hy : Apart B Y) (ht : (spatialGain Ω).test Y) :
    chargeAt Ω U V X ≤ chargeAt Ω A B Y := by
  have hw := cap_anti hab Y
  have hl : chargeAt Ω (cap (cap A Y) d.large) (cap (cap B Y) d.large) d.large ≤
      chargeAt Ω (cap B Y) (cap A Y) d.large := v.dual hw d.apart d.test
  have h₀ : cap (cap A Y) d.large = U := by
    rw [cap, d.before, VonNeumannAlgebra.commutant_commutant]
  have h₁ : cap (cap B Y) d.large = V := by
    rw [cap, d.after, VonNeumannAlgebra.commutant_commutant]
  rw [h₀, h₁] at hl
  have h : chargeAt Ω (cap B Y) (cap A Y) d.large ≤ chargeAt Ω (cap B Y) (cap A Y) Y := by
    have he := d.negligible.const_add (chargeAt Ω (cap B Y) (cap A Y) Y)
    rw [add_zero] at he
    exact ge_of_tendsto he (d.added.mono fun _ hn => hn.bound v hw (cap_apart _ _))
  exact (chargeAt_mono _ _ _ d.cover).trans (hl.trans (h.trans (v.dual hab hy ht)))

variable {N : Net H} {S : Set Point}

/-- A common auxiliary platform suffices for every compact truncation.
No sequence of absolute information bounds is required. -/
structure MovingUpper (Ω : H) (N : Net H) (S : Set Point)
    (U V A B Y : VonNeumannAlgebra H) where
  initial : ℕ → Motion H
  final : ℕ → Motion H
  tests : ℕ → VonNeumannAlgebra H
  initial_limit : ∀ x, Tendsto (fun n => initial n x) atTop (𝓝 x)
  final_limit : ∀ x, Tendsto (fun n => final n x) atTop (𝓝 x)
  capture : ∀ K : Set Point, IsCompact K → K ⊆ S → ∀ᶠ n in atTop, N.alg K ≤ tests n
  cover : ∀ᶠ n in atTop, Nonempty (UpperRectangle Ω
    (conjugate (initial n) U) (conjugate (final n) V) (tests n) A B Y)

theorem MovingUpper.bound (d : MovingUpper Ω N S U V A B Y)
    (v : Vacuum Ω) (h : Pulse.CompactTests N S)
    (huv : U ≤ V) (hx : Apart V (N.alg S)) (hab : A ≤ B)
    (hy : Apart B Y) (ht : (spatialGain Ω).test Y) :
    chargeAt Ω U V (N.alg S) ≤ chargeAt Ω A B Y := by
  apply Pressure.moving_bound v h huv hx d.initial_limit d.final_limit d.capture
  filter_upwards [d.cover] with n hn
  obtain ⟨e⟩ := hn
  exact ⟨Apart.symm (e.cover.trans ((le_join_right _ _).trans_eq e.before)),
    Apart.symm (e.cover.trans ((le_join_right _ _).trans_eq e.after)), e.bound v hab hy ht⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
