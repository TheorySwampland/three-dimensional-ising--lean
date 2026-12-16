module

public import NonGaussianQFT.Annulus.Basic

/-! The marked comparison and the conclusion for a thin prefix at a box.
The ambient finite volume is taken large after fixing all observations. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open Filter

/-- The mean correlation at scale `r`, in the susceptibility convention. -/
def density (ν : CriticalState) (r : ℕ) : ℝ :=
  boxSusceptibility ν r / (r : ℝ)^3

theorem density_pos (ν : CriticalState) {r : ℕ} (hr : 0 < r) : 0 < density ν r :=
  div_pos (ν.boxSusceptibility_pos r) (by positivity)

/-- The probability of hitting a box while avoiding a deterministic mark
set is controlled by the probability for its center, with the same avoidance
event, and by a sum of squared two-point costs. -/
def MarkedBound (ν : CriticalState) (r L : ℕ) (C : ℝ) : Prop :=
  ∀ (s : ℕ), 0 < s → L * r ≤ s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
    ∀ P : Finset Site, (∀ w ∈ P, 0 < w i ∧ L * r ≤ latticeRadius (w - x)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        attached n i (fun A =>
          if ¬ Disjoint A (translate x (box r)) ∧ Disjoint A P then 1 else 0) ≤
        C / density ν r * attached n i (fun A =>
          if x ∈ A ∧ Disjoint A P then 1 else 0) +
        C * (density ν s / density ν r) *
          (∑ w ∈ P, spinCorrelation ν (w - x) ^ 2 / density ν r) + ε

/-- Uniform exponential decay of the probability of hitting a box while
the center has accumulated too little clipped mass. -/
def HasBoxPrefixTail (ν : CriticalState) (d r L : ℕ) (α C ρ : ℝ) : Prop :=
  ∀ t N k : ℕ, 0 < t → k ≤ N → L * r ≤ rad d t N k →
    ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4 * x i →
    ∀ᶠ n in atTop, attached n i (fun A =>
      if ¬ Disjoint A (translate x (box r)) ∧
        prefixScore ν d t N k x A < α * (k : ℝ) then 1 else 0) ≤
      C * ((boxSusceptibility ν (rad d t N 0) / (rad d t N 0 : ℝ)^3) /
        (boxSusceptibility ν r / (r : ℝ)^3)) * ρ^k

end IsingI.BoxHit
end
