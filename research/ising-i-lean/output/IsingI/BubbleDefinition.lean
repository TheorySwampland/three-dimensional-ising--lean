module

public import PositiveFourth.Selection

/-! A single bubble constant for all sufficiently large lattice boxes. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit NonzeroQFT Filter

/-- The normalized sum of squared correlations is bounded uniformly over
all integer radii at least two. -/
def UniformBubble (ν : CriticalState) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤
      C * boxSusceptibility ν n ^ 2 / (n : ℝ)^3

variable {ν : CriticalState} {N : ℕ → ℕ}

theorem UniformBubble.bubbleScales (h : UniformBubble ν) (hN : ∀ j, 2 ≤ N j) :
    BubbleScales ν N := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨hN, C, hC, fun j => hb (N j) (hN j)⟩

/-- Along any diverging sequence a fixed finite prefix suffices to ensure
that every remaining scale satisfies the bound with the same constant. -/
theorem UniformBubble.tail (h : UniformBubble ν) (hN : Tendsto N atTop atTop) :
    ∃ k : ℕ, BubbleScales ν (fun j => N (j + k)) := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hN.eventually (eventually_ge_atTop 2))
  exact ⟨k, h.bubbleScales (fun j => hk (j + k) (Nat.le_add_left _ _))⟩

end IsingI
end
