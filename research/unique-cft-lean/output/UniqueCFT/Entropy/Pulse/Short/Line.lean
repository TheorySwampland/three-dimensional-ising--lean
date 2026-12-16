module

public import UniqueCFT.Entropy.Pulse.RailSchedule

/-! Lower comparison with the straight strip. The recovery depth and
both endpoint margins can depend on the desired error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}

/-- A common lower pair can recover the strip rate by lowering one
exterior wedge on an arbitrarily long interior interval. -/
def Line (r : RailSchedule N Ω R) (v : Vacuum Ω) (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A D L₀ : ℝ, 0 < A ∧ 0 < D ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ i j : Rails.GuardedPair (2*R) L,
    i.val.g = (fun _ => 0) → i.val.k = (fun _ => 2*R) → j ≤ i →
    (∀ x, A ≤ x → x ≤ L-A → 2*R+D ≤ j.val.k x) →
    (z-ε)*L ≤ ((r.windows L).family v).cost j i

end UniqueCFT.Entropy.Pulse.Short
end
