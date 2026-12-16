module

public import UniqueCFT.Entropy.Pulse.Short.Line
public import UniqueCFT.Geometry.Pulse.Short.Room

/-! Uniform local fees on the dyadic widths needed by the short rail
construction. The larger reference can stay fixed while disjoint or
overlapping changes are paid below it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}

structure Budget (r : RailSchedule N Ω R) (v : Vacuum Ω) (G : ℝ → ℝ) : Prop where
  nonneg : ∀ ρ, 0 ≤ G ρ
  large : Summable (fun j : ℕ => G (2^j * (2*R)) / 2^j)
  small : Summable (fun j : ℕ => G ((2*R) / 2^j) / 2^j)
  bound : ∀ {L ρ s : ℝ}, 0 < ρ → 0 < s → (∃ n j : ℕ, ρ = (2*R)/2^n*2^j) →
    ∀ i j b : Rails.GuardedPair (2*R) L, i ≤ j → j ≤ b →
    (∀ x ∈ tsupport (j.val.g-i.val.g), Room b.val 128 ρ s x) →
    (∀ x ∈ tsupport (i.val.k-j.val.k), Room b.val.swap 128 ρ s x) →
    ((r.windows L).family v).cost i j ≤ G ρ/(s*ρ) *
      ((∫ x, j.val.g x-i.val.g x) + (∫ x, i.val.k x-j.val.k x))

end UniqueCFT.Entropy.Pulse.Short
end
