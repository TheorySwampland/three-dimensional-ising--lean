module

public import UniqueCFT.Lattice.Isolated.ExteriorShell
public import UniqueCFT.Lattice.Isolated.TailGeometry
public import UniqueCFT.Lattice.Isolated.Average

/-!
# Vanishing cost of the omitted planar exterior

The physical cutoff can be chosen before the mesh, simultaneously for
almost every sampling frame. The bounded observation need not be a disk.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep Filter MeasureTheory Metric Set QFTModel.Ising3D

theorem tail (ν : CriticalState) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {B : Set ℂ} (hB : Window B) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, B ⊆ ball 0 L ∧ ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
      planeEntropy ν (sites ω (magnify (N n) B)) +
        planeEntropy ν (sites ω (magnify (N n) (ball 0 L))) -
        planeEntropy ν (sites ω (magnify (N n) (ball 0 L)) \ sites ω (magnify (N n) B)) ≤ ε := by
  obtain ⟨d,h⟩ := exterior_ratio ν hε
  obtain ⟨L,hL,he⟩ := tail_geometry hN hB d
  refine ⟨L,hL,he.mono fun _ hw => hw.mono fun _ hn => ?_⟩
  obtain ⟨hi,o,r,hr,hP,hQ⟩ := hn
  exact h o r hr hi hP hQ

theorem smallTail (ν : CriticalState) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {B : Set ℂ} (hB : Window B) : SmallTail ν N B :=
  fun _ he => tail ν hN hB he

end UniqueCFT.Isolated
end
