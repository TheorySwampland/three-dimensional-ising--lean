module

public import UniqueCFT.Lattice.Loop.Anchor.Bound
public import UniqueCFT.Entropy.Loop.Anchor.Slice
public import UniqueCFT.Lattice.Loop.Force
public import UniqueCFT.Lattice.Inner.Symmetry
public import UniqueCFT.Lattice.Mutual.Exterior
public import UniqueCFT.Lattice.Strip.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same finite-arm excess estimate pays for every two-radius
sample. Only integration over the auxiliary disk radius remains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open MeasureTheory Set Real QFTModel.Ising3D

variable (ν : CriticalState) {ε β N u : ℝ}

theorem on_band (hε : 0 < ε) (h₀ : ε ≤ 1/1048576) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ β ∈ Icc (ε/4) ε, ∀ N : ℝ, 0 < N →
      ∀ u ∈ Icc (lower ε) (2*lower ε),
      (∫ z, amount (planeEntropy ν) N β z) ≤
        3 * (2/rate ε * (E + 2*excess (planeEntropy ν) (N*u) (8*N))) := by
  obtain ⟨E,hE,he⟩ := Layout.uniform ν _ (ratio_pos hε).le
  refine ⟨E,hE,?_⟩
  intro β hβ N hn u hu
  have h : Band ε β := ⟨hε,h₀,hβ⟩
  apply amount_integral (planeStripEntropy ν) _ h.positive.le
  intro s hs
  obtain ⟨g,hg,hT,hd,hL,hr⟩ := h.choose hn hs hu
  have hh := he g.toLayout hr _ _ _ g.junction g.window_active g.window_plate g.window_upper
  rw [hd,hL] at hh
  exact (h.slice hg (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (planeExteriorDecay ν) hn hT hs).trans
      (mul_le_mul_of_nonneg_left hh (div_nonneg zero_le_two (rate_pos hε h₀).le))

end UniqueCFT.Entropy.Sweep.Anchor
end
