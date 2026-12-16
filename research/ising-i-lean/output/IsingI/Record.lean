module

public import IsingI.Record.Large

/-! A long tent chain in the absence of a uniform square bubble bound.
The chain ends at a prescribed buffer above a dyadic bubble record. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

/-- Choose the outer comparison constant before any annular parameters.
The exponent loss is chosen after d and L. Then any buffer multiple M is
allowed, changing only the terminal mass constant J. The chain can be
arbitrarily long after all those choices. -/
theorem exists_record_chain (ν : CriticalState) (h : ¬ UniformBubble ν)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ d : ℕ, 2 ≤ d → ∀ L : ℝ, 1 < L →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ M : ℕ, 1 ≤ M →
        ∃ J : ℝ, 0 < J ∧ ∀ N₀ : ℕ,
          ∃ r t N : ℕ, 0 < r ∧ IsBubbleRecord ν δ r ∧
            M * r ≤ t ∧ t < d^16 * (M * r) ∧ N₀ ≤ N ∧
            let s := rad d t N 0
            boxSusceptibility ν (s*m^4) ≤ 4 * (m : ℝ)^7 * boxSusceptibility ν s ∧
            (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤
              C₀ * ((d : ℝ)^24 * L)^j * boxSusceptibility ν (rad d t N j)) ∧
            boxSusceptibility ν s ^ 2 / (s : ℝ)^3 ≤
              J * (boxSusceptibility ν r ^ 2 / (r : ℝ)^3) * (L^2)^N := by
  obtain ⟨C₀, h₀, hchain⟩ := exists_large_record_chain ν h m hm
  refine ⟨C₀, h₀, ?_⟩
  intro d hd L hL
  obtain ⟨δ, hδ, hδ', hnext⟩ := hchain d hd L hL
  refine ⟨δ, hδ, hδ', ?_⟩
  intro M hM
  obtain ⟨J, hJ, hlong⟩ := hnext 0 M hM
  refine ⟨J, hJ, ?_⟩
  intro N₀
  obtain ⟨r, t, N, hr, _, hrest⟩ := hlong N₀
  exact ⟨r, t, N, hr, hrest⟩

end IsingI
end
