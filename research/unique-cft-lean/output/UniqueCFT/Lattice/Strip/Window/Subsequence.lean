module

public import UniqueCFT.Lattice.Strip.Window.Fixed

/-! Real scales from integer subsequences.

A failed strict inequality persists on a subsequence. After passing to
strictly increasing integer parts one may extract again to obtain a
realization. The Hilbert data need not be selected simultaneously for
the original sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep QFTModel.Ising3D

variable {S : Finset Sweep.Site → ℝ} {J : ℝ → ℝ → ℝ → ℝ} {N : ℕ → ℝ}

/-- Strict lower and upper comparisons descend from arbitrary further
subsequences. -/
theorem fixed_of_subsequences
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      FixedRectangles S J (N ∘ φ ∘ ψ)) : FixedRectangles S J N where
  upper := by
    intro w hw D L Z ε hD hL hZ he hg y hy
    by_contra hn
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    obtain ⟨ψ, _, ht⟩ := h φ hφ
    obtain ⟨n, hh⟩ := (ht.upper w hw D L Z ε hD hL hZ he hg y hy).exists
    exact hbad (ψ n) hh
  lower := by
    intro w hw D L ε hD hL he y hy
    by_contra hn
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    obtain ⟨ψ, _, ht⟩ := h φ hφ
    obtain ⟨n, hh⟩ := (ht.lower w hw D L ε hD hL he y hy).exists
    exact hbad (ψ n) hh

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Only strictly increasing integer meshes have to be realized.
A further extraction may change the vacuum and the local algebras,
provided that the same continuum rectangle values are retained. -/
theorem fixed_of_integer_trials (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → StrictMono (fun n => ⌊N (φ n)⌋₊) →
      ∃ (ψ : ℕ → ℕ) (Ω : H) (M : Set ℂ → VonNeumannAlgebra H), StrictMono ψ ∧
        Trials Ω M (fun n => (⌊N (φ (ψ n))⌋₊ : ℝ)) ∧ Values Ω M J) :
    FixedRectangles (planeEntropy ν) J N := by
  apply fixed_of_subsequences
  intro φ hφ
  obtain ⟨θ, hθ, ht⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_nat_floor_atTop.comp (hN.comp hφ.tendsto_atTop))
  obtain ⟨ψ, Ω, M, hψ, hh, hv⟩ := h (φ ∘ θ) (hφ.comp hθ) ht
  have hm := hθ.comp hψ
  exact ⟨θ ∘ ψ, hm, hh.fixedRectangles_floor ν
    (hN.comp (hφ.comp hm).tendsto_atTop) hv⟩

end UniqueCFT.StripWindow
end
